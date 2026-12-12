"""The second emitter: C over the shared model of memory. All C here was written for UORC.

The agreement tests need the other lane's prelude and evaluator, which this repository does not copy:
set UORC_MODELLED to the folder that holds prelude.lex and evaluate.py. Without it they are skipped.
"""
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from uorc import agree, lift, modelled  # noqa: E402


class Emit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.unit, functions = modelled.load("clang", list(lift.DIALECT), "tests/c/memory.c", str(ROOT))
        cls.nodes = {f["name"]: f for f in functions}

    def text(self, name):
        return modelled.emit(self.unit, self.nodes[name])[1]

    def test_every_function_of_the_memory_fixture_is_emitted(self):
        self.assertEqual(len(self.nodes), 14)
        for name in self.nodes:
            self.assertTrue(self.text(name).startswith("definition{\n  name: k_%s_u0," % name))

    def test_a_field_is_read_at_the_offset_and_width_clang_states(self):
        self.assertIn("(kLoad4 memory v1)", self.text("read_count"))
        self.assertIn("(let v1 : UInt64 := (kAdd r0 (4 : UInt64));", self.text("read_count"))
        self.assertIn("(kStore1 memory r0 ", self.text("set_tag"))

    def test_the_shape_the_other_lane_reads(self):
        text = self.text("bump")
        self.assertIn("parameters: [memory : (Map UInt64 UInt8), callbacks : (Map UInt64 (Fn (UInt64) ", text)
        self.assertIn("fuel : Nat, r0 : UInt64, r1 : UInt64],\n  result: (Option Ran),", text)
        self.assertTrue(text.endswith("  axioms: [Quot.sound, propext]\n}\n"))
        self.assertIn("(ctor Option.some [Ran] (ctor Ran.returned m", text)

    def test_what_c_leaves_undefined_is_no_claim(self):
        text = self.text("ratio")
        self.assertIn("(kUdiv ", text)                                             # none on a zero divisor
        self.assertIn("(prim less_than ", text)                                    # a shift by the width or more
        self.assertIn("else (ctor Option.none [Ran])", text)

    def test_a_branch_that_reads_memory_is_evaluated_only_when_taken(self):
        self.assertIn("(if (prim equal r0 (0 : UInt64) : Bool) then (ctor Option.some [UInt64] ", self.text("null_safe"))

    def test_the_record_the_other_lanes_workspace_reads(self):
        node = self.nodes["store_at"]
        name, text, widths = modelled.emit(self.unit, node)
        r = modelled.record(self.unit, node, name, text, widths)
        self.assertEqual((r["symbol"], r["name"], r["arguments"], r["pointers"], r["returns"], r["widths"], r["internal"]),
                         ("store_at", "k_store_at_u0", 3, [0], 0, [64, 32, 32], False))
        self.assertIn("kStore4", r["helpers"])

    def test_refusals_carry_the_registers_words(self):
        unit, functions = modelled.load("clang", list(lift.DIALECT), "fixtures/refused.c", str(ROOT))
        causes = {}
        for f in functions:
            try:
                modelled.emit(unit, f)
            except modelled.Refuse as r:
                causes[f["name"]] = r.cause
        self.assertEqual(causes, {"sum_to": "loop", "count_call": "global variable", "report": "call", "half": "float",
                                  "pair_sum": "struct or union value", "pick": "switch", "twice_sum": "call"})


@unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and evaluator")
class Agree(unittest.TestCase):
    def test_the_models_answer_as_the_compiled_originals_do(self):
        rows = agree.check("tests/c/memory.c", str(ROOT))
        self.assertEqual([r["verdict"] for r in rows], ["emitted"] * 14)
        self.assertEqual(sum(r["differ"] for r in rows), 0)
        self.assertGreaterEqual(sum(r["agree"] for r in rows), 300)
        for r in rows:
            self.assertGreater(r["agree"], 0, r["name"])

    def test_a_planted_defect_is_seen(self):
        def planted(text):   # one field offset raised by one
            return text.replace("name: k_read_count_u0,", "name: k_read_count_u0,").replace("(kAdd r0 (4 : UInt64))", "(kAdd r0 (5 : UInt64))") \
                if "k_read_count_u0" in text else text
        rows = {r["name"]: r for r in agree.check("tests/c/memory.c", str(ROOT), change=planted)}
        self.assertGreater(rows["read_count"]["differ"], 0)
        self.assertEqual(rows["set_tag"]["differ"], 0)

    def test_calls_files_in_the_form_the_compiled_driver_reads(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            agree.check("tests/c/memory.c", str(ROOT), vectors=4, calls=tmp)
            words = (pathlib.Path(tmp) / "set_tag.calls").read_text().splitlines()[0].split(" ")
            self.assertEqual(len(words), 8)                                    # address, three registers, ret, e0, regs, one window
            regs = [int(r, 16) for r in words[6].split(",")]
            self.assertEqual((words[0], words[5], len(regs), regs[0] % 16), ("0", "0", 6, 0))
            before, after = words[7].split(">")
            self.assertEqual((len(before), len(after)), (128, 128))
            self.assertEqual((after[:2], after[2:]), (format(regs[1] & 255, "02x"), before[2:]))   # the tag byte, and nothing else, changed
            agree.check("fixtures/refused.c", str(ROOT), calls=tmp)
            self.assertIn(" trap:fpe ", (pathlib.Path(tmp) / "divide.calls").read_text())

    def test_a_call_that_traps_the_original_is_no_claim(self):
        rows = {r["name"]: r for r in agree.check("fixtures/refused.c", str(ROOT))}
        self.assertEqual((rows["divide"]["differ"], rows["shift_by"]["differ"]), (0, 0))
        self.assertGreater(rows["divide"]["no_claim"], 0)


if __name__ == "__main__":
    unittest.main()
