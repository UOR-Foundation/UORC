"""The second emitter: C over the shared model of memory. All C here was written for UORC.

The agreement tests need the other lane's prelude and evaluator, which this repository does not copy:
set UORC_MODELLED to the folder that holds prelude.lex and evaluate.py. Without it they are skipped.
"""
import os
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
        self.assertEqual(causes, {"half": "float",
                                  "pair_sum": "struct or union value"})


class Calls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.unit, functions = modelled.load("clang", list(lift.DIALECT), "tests/c/calls.c", str(ROOT))
        cls.nodes = {f["name"]: f for f in functions}

    def test_a_call_is_answered_by_the_imports_map_and_threads_memory(self):
        name, text, _ = modelled.emit(self.unit, self.nodes["put_twice"])
        key = modelled.import_id("put")
        self.assertIn(f"(kImport imports ({key} : UInt64) memory r0 v1 v2 (0 : UInt64) (0 : UInt64) (0 : UInt64))", text)
        self.assertIn("| Ran.trapped => (ctor Option.some [Ran] (ctor Ran.trapped)) | Ran.returned m4 u5 =>", text)
        self.assertIn(f"(kImport imports ({key} : UInt64) m4 ", text)         # the second call sees the first call's memory
        self.assertIn("imports : (Map UInt64 (Fn ((Map UInt64 UInt8)) ", text)
        self.assertEqual(modelled.BOUNDARIES[name], [("put", 3, False)])

    def test_the_key_is_the_other_lanes(self):
        import hashlib
        self.assertEqual(modelled.import_id("put"), int.from_bytes(hashlib.sha256(b"put").digest()[:8], "little"))

    def test_a_function_without_calls_takes_no_imports(self):
        self.assertNotIn("imports", modelled.emit(self.unit, self.nodes["clamp_index"])[1])

    def test_the_record_lists_the_boundaries(self):
        node = self.nodes["total_after"]
        name, text, widths = modelled.emit(self.unit, node)
        r = modelled.record(self.unit, node, name, text, widths)
        self.assertEqual((r["imports"], r["boundaries"]), (True, [["clamp_index", 1, False], ["put", 3, False]]))


class Frame(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.unit, functions = modelled.load("clang", list(lift.DIALECT), "tests/c/frame.c", str(ROOT))
        cls.nodes = {f["name"]: f for f in functions}

    def text(self, name):
        return modelled.emit(self.unit, self.nodes[name])[1]

    def test_every_function_of_the_frame_fixture_is_emitted(self):
        self.assertEqual(len(self.nodes), 13)
        for name in self.nodes:
            self.text(name)

    def test_the_frame_is_at_the_other_lanes_addresses(self):
        import re
        unit, functions = modelled.load("clang", list(lift.DIALECT), "tests/c/frame.c", str(ROOT))
        texts = {f["name"]: modelled.emit(unit.at(0) if f is functions[0] else unit, f)[1] for f in functions}
        slots = [int(a) for a in re.findall(r"\((\d+) : UInt64\)", "".join(texts.values())) if modelled.STACK_BASE <= int(a) < modelled.STACK_BASE + (1 << 26)]
        self.assertEqual(min(slots), modelled.STACK_BASE)
        fills = [int(a) for a in __import__("re").findall(r"\(kFill memory \((\d+) : UInt64\)", "".join(texts.values()))]
        self.assertTrue(fills and all(a % 16 == 0 for a in fills))   # each object starts 16-aligned; its members lie inside it
        self.assertRegex(texts["pick3"], r"\(kFill memory \(\d+ : UInt64\) \(0 : UInt8\) 16\)")
        self.assertRegex(texts["bump_parameter"], r"(?s)^.*body: \(let v1 : UInt64 := \(prim bit_and r0 .*\(match \(kStore4 memory \(\d+ : UInt64\) v1\)")
        self.assertRegex(texts["swap_sum"], r"\(kAdd \(\d+ : UInt64\) \(4 : UInt64\)\)")      # member b of a local struct

    def test_no_two_functions_of_a_unit_share_a_frame(self):
        import re
        unit, functions = modelled.load("clang", list(lift.DIALECT), "tests/c/frame.c", str(ROOT))
        owners = {}
        for f in functions:
            for a in set(re.findall(r"\(kFill memory \((\d+) : UInt64\)|kStore\d \w+ \((\d+) : UInt64\)", modelled.emit(unit, f)[1])):
                for spot in filter(None, a):
                    self.assertIn(owners.setdefault(spot, f["name"]), (f["name"],))
        self.assertEqual(modelled.load("clang", list(lift.DIALECT), "tests/c/frame.c", str(ROOT))[0].at(2).next_stack, modelled.STACK_BASE + (2 << 26))

    def test_a_frame_that_a_callee_could_reach_is_marked(self):
        self.text("twice")
        self.assertTrue(modelled.FRAMED["k_twice_u0"])
        self.text("add_to")
        self.assertFalse(modelled.FRAMED["k_add_to_u0"])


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

    def test_calls_agree_with_what_the_original_callees_did(self):
        rows = agree.check("tests/c/calls.c", str(ROOT))
        self.assertEqual([r["verdict"] for r in rows], ["emitted"] * 6)
        self.assertEqual((sum(r["differ"] for r in rows), sum(r["agree"] for r in rows)), (0, 136))
        checked = next(r for r in rows if r["name"] == "checked")   # report is only declared: a call reaching it tests nothing
        self.assertEqual((checked["no_claim"], checked["stubbed"]), (8, 8))

    def test_planted_defects_in_calls_are_seen(self):
        def swapped(text):   # the second call's two integer arguments swapped
            return text.replace("m4 r0 v6 v7", "m4 r0 v7 v6") if "k_put_twice_u0" in text else text

        def stale(text):     # the result read from the memory before the second call
            return text.replace("(kLoad4 m9 r0)", "(kLoad4 m4 r0)") if "k_put_twice_u0" in text else text

        # a defect in what checked does after report traps cannot be seen: report is only stubbed, so those calls claim nothing
        for change, name in ((swapped, "put_twice"), (stale, "put_twice")):
            rows = {r["name"]: r for r in agree.check("tests/c/calls.c", str(ROOT), change=change)}
            self.assertGreater(rows[name]["differ"], 0, change.__name__)

    def test_frames_agree_and_a_read_before_a_write_is_no_claim(self):
        rows = {r["name"]: r for r in agree.check("tests/c/frame.c", str(ROOT))}
        self.assertEqual(sum(r["differ"] for r in rows.values()), 0)
        for name in ("pick3", "swap_sum", "via_pointer", "zeroed", "bump_parameter", "pair_first"):
            self.assertEqual(rows[name]["agree"], 24, name)
        self.assertGreater(rows["half_set"]["no_claim"], 0)    # a[1] read before it is set
        self.assertEqual(rows["twice"]["agree"], 24)          # a callee given the frame's address: matched by the bytes behind it
        self.assertEqual(rows["byte_buffer"]["agree"], 24)    # a byte pointer into a local array: spanned to the array's end
        self.assertEqual(rows["sum_filled"]["no_claim"], 24)  # an out-array never written by the caller: nothing to match by

    def test_a_callee_writing_into_the_frame_is_recorded_and_replayed(self):
        import re
        rows = {r["name"]: r for r in agree.check("tests/c/frame.c", str(ROOT))}
        self.assertEqual((rows["twice"]["agree"], rows["twice"]["differ"]), (24, 0))

        def elsewhere(text):   # the frame's address handed to the callee raised by 4: the bytes behind it no longer match
            return re.sub(r"(kImport imports \(\d+ : UInt64\) \w+ )\((\d+) : UInt64\)", lambda m: f"{m.group(1)}({int(m.group(2)) + 4} : UInt64)", text) \
                if "k_twice_u0" in text else text
        rows = {r["name"]: r for r in agree.check("tests/c/frame.c", str(ROOT), change=elsewhere)}
        self.assertEqual(rows["twice"]["agree"], 0)
        self.assertGreater(rows["twice"]["differ"] + rows["twice"]["no_claim"], 0)

    def test_the_span_runs_to_the_end_of_the_callers_object(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            agree.check("tests/c/frame.c", str(ROOT), calls=tmp)
            words = [w for w in (pathlib.Path(tmp) / "byte_buffer.calls").read_text().split() if w.startswith("imp:put_bytes:")]
            self.assertTrue(words and all(w.split(":")[3].startswith("*01020304,") for w in words))   # all 4 bytes, from a char pointer
            words = [w for w in (pathlib.Path(tmp) / "sum_filled.calls").read_text().split() if w.startswith("imp:fill_three:")]
            self.assertTrue(words and all(len(w.split(":")[3].split(",")[0]) == 1 + 24 for w in words))   # int a[3]: 12 bytes, not 4

    def test_planted_defects_in_frames_are_seen(self):
        import re

        def unfilled(text):   # the zero fill of {0} left out: the model would read missing bytes, never a wrong one
            return re.sub(r"\(kFill memory \(\d+ : UInt64\) \(0 : UInt8\) 32\)", "(ctor Option.some [(Map UInt64 UInt8)] memory)", text) if "k_zeroed_u0" in text else text

        def member(text):     # member b of a local struct read at member a's offset
            return re.sub(r"\(kAdd (\(\d+ : UInt64\)) \(4 : UInt64\)\)", r"\1", text) if "k_pair_first_u0" in text else text
        rows = {r["name"]: r for r in agree.check("tests/c/frame.c", str(ROOT), change=unfilled)}
        self.assertEqual((rows["zeroed"]["agree"], rows["zeroed"]["differ"]), (0, 0))   # the defect shows as no claim on every call
        rows = {r["name"]: r for r in agree.check("tests/c/frame.c", str(ROOT), change=member)}
        self.assertGreater(rows["pair_first"]["differ"], 0)

    def test_a_call_that_traps_the_original_is_no_claim(self):
        rows = {r["name"]: r for r in agree.check("fixtures/refused.c", str(ROOT))}
        self.assertEqual((rows["divide"]["differ"], rows["shift_by"]["differ"]), (0, 0))
        self.assertGreater(rows["divide"]["no_claim"], 0)


@unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and evaluator")
class KernelUnits(unittest.TestCase):
    """A unit read by its kbuild command, run natively as a user-space program: tests/c/kunit is written for these tests."""
    KUNIT = ROOT / "tests/c/kunit"

    def unit(self, name, **kw):
        from uorc import signatures
        compiler, flags, source = signatures.read_command(str(self.KUNIT / f"lib/.{name}.o.cmd"))
        return agree.check(source, str(self.KUNIT), compiler=compiler, flags=flags, **kw)

    def test_the_harness_keeps_the_units_text_and_drops_kernel_only_code_generation(self):
        from uorc import signatures
        _, flags, source = signatures.read_command(str(self.KUNIT / "lib/.unit.o.cmd"))
        kept = agree.harness_flags(flags, source)
        for gone in ("-mcmodel=kernel", "-ffreestanding", "-mno-red-zone", "-pg", "-mfentry", "-mretpoline-external-thunk",
                     "-mfunction-return=thunk-extern", "-fstack-protector-strong", "-mstack-protector-guard-reg=gs", "-mskip-rax-setup"):
            self.assertNotIn(gone, kept)
        for stays in ("-nostdinc", "-I./include", "-include", "./include/kconf.h", "-D__KERNEL__", "-DLIMIT=7"):
            self.assertIn(stays, kept)
        self.assertEqual(kept[-2:], ["-iquote", "lib"])

    def test_a_unit_under_its_own_flags_agrees_and_writes_calls(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            rows = self.unit("unit", calls=tmp)
            files = sorted(p.name for p in pathlib.Path(tmp).iterdir())
        judged = {r["name"]: (r["agree"], r["differ"]) for r in rows}
        self.assertEqual(files, sorted(f"{r['name']}.calls" for r in rows if r["agree"] + r["differ"] + r["no_claim"]))
        self.assertEqual({n: v for n, v in judged.items() if v == (24, 0)},
                         {n: (24, 0) for n in ("bump", "scale", "from_base", "below_zero", "steps",
                                               "counted", "none_given", "five", "use_five", "main")})
        self.assertEqual((judged["drop_pair"], judged["wrap_2"]), ((0, 0), (0, 0)))
        by = {r["name"]: r for r in rows}
        self.assertEqual((by["depth"]["agree"], by["depth"]["differ"], by["depth"]["no_claim"]), (18, 0, 6))   # its stack runs out: no claim
        self.assertEqual((by["down"]["verdict"], by["from_asm"]["verdict"]), ("refused", "refused"))
        for name in ("through_helper", "chilly", "tally", "via_fn"):   # each calls a function only stubbed here: no call of it tests anything
            self.assertEqual((by[name]["agree"], by[name]["no_claim"], by[name]["stubbed"]), (0, 24, 24), name)
        causes = {r["name"]: r["cause"] for r in rows}
        self.assertIn("struct", causes["drop_pair"])    # a callee returning a struct: its calls cannot be printed yet
        self.assertIn("macro", causes["wrap_2"])        # the call is written inside the macro that writes the function

    def test_a_planted_defect_in_a_unit_is_seen(self):
        rows = {r["name"]: r for r in self.unit("unit", change=lambda t: t.replace("(7 : UInt64)", "(8 : UInt64)"))}
        self.assertGreater(rows["bump"]["differ"], 0)

    def test_modelled_writes_for_a_unit_the_text_agree_evaluates(self):
        import json
        import subprocess
        import tempfile
        emitted = []
        self.unit("unit", emitted=emitted)
        with tempfile.TemporaryDirectory() as tmp:
            records = pathlib.Path(tmp) / "records.json"
            r = subprocess.run([sys.executable, "-m", "uorc", "modelled", "--cmd", str(self.KUNIT / "lib/.unit.o.cmd"),
                                "--root", str(self.KUNIT), "--records", str(records)], capture_output=True, cwd=ROOT,
                               env={**os.environ, "PYTHONPATH": str(ROOT / "src")})
            self.assertEqual(r.returncode, 0, r.stderr.decode(errors="replace"))
            self.assertEqual(r.stdout.decode(), "".join(t + "\n" for t in emitted).replace("\n", os.linesep))
            lifted = {x["name"]: x for x in json.loads(records.read_text())["lifted"]}
        self.assertEqual(lifted["k_from_base_u0"]["globals"], [{"name": "g_shared_base", "symbol": "shared_base", "unit": None}])

    def test_an_extern_object_of_a_type_never_completed_gets_raw_storage(self):
        rows = {r["name"]: r for r in self.unit("opaque")}
        self.assertEqual((rows["plain"]["agree"], rows["plain"]["differ"]), (24, 0))

    def test_a_unit_whose_harness_does_not_compile_is_refused_with_clangs_line(self):
        with self.assertRaises(modelled.Refuse) as caught:   # the unit defines a name the harness also defines
            self.unit("clash")
        self.assertIn("error:", str(caught.exception))
        self.assertIn("uorc_r", str(caught.exception))

    def test_a_unit_that_does_not_load_names_clangs_error_not_the_include_chain(self):
        from uorc import signatures
        compiler, flags, source = signatures.read_command(str(self.KUNIT / "lib/.unit.o.cmd"))
        with self.assertRaises(signatures.Refused) as caught:
            agree.check(source, str(self.KUNIT), compiler=compiler, flags=[f for f in flags if f != "-D__KERNEL__"])
        self.assertIn("error:", str(caught.exception))
        self.assertNotIn("In file included from", str(caught.exception))


if __name__ == "__main__":
    unittest.main()


class Loops(unittest.TestCase):
    """A loop is its own definition that matches on the fuel first; nested loops call each other, as one mutual group."""

    def setUp(self):
        self.unit, self.nodes = modelled.load("clang", list(lift.DIALECT), "tests/c/loops.c", str(ROOT))

    def text(self, name):
        return modelled.emit(self.unit, next(n for n in self.nodes if n["name"] == name))[1]

    def test_every_loop_is_emitted(self):
        self.assertEqual(len(self.nodes), 10)
        for n in self.nodes:
            modelled.emit(self.unit, n)

    def test_a_loop_spends_fuel_and_out_of_fuel_is_no_claim(self):
        text = self.text("sum_to")
        self.assertIn("name: k_sum_to_u0_l0,", text)
        self.assertIn("(match fuel | Nat.zero => (ctor Option.none [Ran]) | Nat.succ rest => ", text)
        self.assertIn("recursive_argument: fuel", text)
        self.assertRegex(text, r"\(k_sum_to_u0_l0 memory callbacks rest ")
        self.assertLess(text.index("name: k_sum_to_u0_l0,"), text.index("name: k_sum_to_u0,"))   # defined before its use

    def test_nested_loops_are_one_mutual_group(self):
        text = self.text("table")
        self.assertEqual(text.count("mutual: k_table_u0_g0"), 2)
        self.assertNotIn("mutual", self.text("two_loops"))   # one after the other: no cycle between them

    def test_a_local_never_set_before_the_loop_and_read_after_it_is_refused(self):
        unit, nodes = modelled.load("clang", list(lift.DIALECT), "tests/c/loops_refused.c", str(ROOT))
        if True:
            with self.assertRaises(modelled.Refuse) as caught:
                modelled.emit(unit, nodes[0])
            self.assertEqual(caught.exception.cause, "read of a local before it is set")


@unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and evaluator")
class LoopsAgree(unittest.TestCase):
    def test_loops_answer_as_the_compiled_originals_do(self):
        rows = agree.check("tests/c/loops.c", str(ROOT))
        self.assertEqual([r["verdict"] for r in rows], ["emitted"] * 10)
        self.assertEqual(sum(r["differ"] for r in rows), 0)
        for r in rows:
            self.assertEqual(r["agree"], 24, r["name"])

    def test_planted_defects_in_loops_are_seen(self):
        import re

        def step(text):     # the for's i++ made i += 2
            return re.sub(r"\(kAdd (x\d+) \(1 : UInt64\)\)", r"(kAdd \1 (2 : UInt64))", text) if "k_sum_to_u0_l0" in text else text

        def swapped(text):  # the way round the inner loop hands i and j over the other way
            return re.sub(r"\(k_table_u0_l1 (\w+) callbacks rest (\w+) (\w+) (\w+) (\w+)\)", r"(k_table_u0_l1 \1 callbacks rest \2 \3 \5 \4)", text) \
                if "k_table_u0_l1" in text else text
        for change, name in ((step, "sum_to"), (swapped, "table")):
            rows = {r["name"]: r for r in agree.check("tests/c/loops.c", str(ROOT), change=change)}
            self.assertGreater(rows[name]["differ"], 0, name)


@unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and evaluator")
class Expressions(unittest.TestCase):
    """Statement expressions, __builtin_expect, the comma, and assignments and increments used as values."""

    def test_they_answer_as_the_compiled_originals_do(self):
        rows = {r["name"]: r for r in agree.check("tests/c/exprs.c", str(ROOT))}
        self.assertEqual(sum(r["differ"] for r in rows.values()), 0)
        for name in ("smaller", "guarded", "with_store", "comma", "chained", "bump", "count_down", "add_through",
                     "name_length", "generic", "known"):
            self.assertEqual(rows[name]["agree"], 24, name)

    def test_a_write_on_one_side_of_a_condition_is_refused_not_dropped(self):
        rows = {r["name"]: r for r in agree.check("tests/c/exprs.c", str(ROOT))}
        self.assertEqual(rows["walk"]["verdict"], "refused")
        self.assertTrue(rows["walk"]["cause"].startswith("effect in a condition"))

    def test_a_planted_defect_is_seen(self):
        def later(text):   # (*p)++ given the new value, as ++*p would be
            return text.replace("(prim bit_xor", "(prim bit_xor") if "k_bump_u0" not in text else \
                __import__("re").sub(r"\(kMul (v\d+) \(100 : UInt64\)\)", lambda m: f"(kMul (kAdd {m.group(1)} (1 : UInt64)) (100 : UInt64))", text)
        rows = {r["name"]: r for r in agree.check("tests/c/exprs.c", str(ROOT), change=later)}
        self.assertGreater(rows["bump"]["differ"], 0)


@unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and evaluator")
class Globals(unittest.TestCase):
    """A global is memory at an address its own parameter gives, as the other lane names it; constant data the file
    states is stored at an address made up for it before the body runs."""

    @unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and evaluator")
    def test_calls_lines_carry_each_named_global_around_the_call(self):
        import re
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            agree.check("tests/c/globals.c", str(ROOT), calls=tmp)
            lines = (pathlib.Path(tmp) / "next_count.calls").read_text().splitlines()
        self.assertEqual(len(lines), 24)
        for ln in lines:
            words = [w for w in ln.split() if w.startswith("g:")]
            self.assertEqual(len(words), 1)
            _, address, was, now = words[0].split(":")
            self.assertRegex(address, r"^[0-9a-f]+$")
            self.assertEqual(len(bytes.fromhex(was)), len(bytes.fromhex(now)))
            self.assertNotEqual(was, now)   # next_count bumps the counter

    def test_the_forms_are_the_other_lanes(self):
        unit, nodes = modelled.load("clang", list(lift.DIALECT), "tests/c/globals.c", str(ROOT))
        text = {n["name"]: modelled.emit(unit, n)[1] for n in nodes}
        self.assertIn("parameters: [g_counter : UInt64, memory : ", text["next_count"])
        self.assertIn("parameters: [g_seen_u0 : UInt64, memory : ", text["note"])   # a static global: named for its unit
        self.assertNotIn("g_table", text["lookup"])                                 # constant data: placed, no parameter
        self.assertRegex(text["lookup"], r"\(kStore8 memory \(\d+ : UInt64\) \(\d+ : UInt64\)\)")
        self.assertEqual(modelled.GLOBALS["k_add_counter_u0"][0][:2], ("g_counter", "counter"))
        node = next(n for n in nodes if n["name"] == "note")
        name, body, widths = modelled.emit(unit, node, 3)
        self.assertEqual(modelled.record(unit, node, name, body, widths, 3)["globals"], [{"name": "g_seen_u3", "symbol": "seen", "unit": 3}])

    def test_they_answer_as_the_compiled_originals_do(self):
        rows = {r["name"]: r for r in agree.check("tests/c/globals.c", str(ROOT))}
        self.assertEqual(sum(r["differ"] for r in rows.values()), 0)
        for name in ("next_count", "note", "lookup", "first_char", "local_string", "add_counter"):
            self.assertEqual(rows[name]["agree"], 24, name)
        self.assertEqual(rows["name_of"]["no_claim"], 24)   # an address the model made up: the original's is elsewhere

    def test_planted_defects_are_seen(self):
        import re

        def table(text):    # one byte of the constant table changed
            return re.sub(r"\(kStore8 memory (\(\d+ : UInt64\)) \((\d+) : UInt64\)\)", lambda m: f"(kStore8 memory {m.group(1)} ({int(m.group(2)) ^ 1} : UInt64))", text) \
                if "k_lookup_u0" in text else text

        def unsaved(text):  # counter += v written 64 bytes past counter: counter itself keeps its old value
            return text.replace("(kStore4 memory g_counter ", "(kStore4 memory (kAdd g_counter (64 : UInt64)) ") if "k_add_counter_u0" in text else text
        rows = {r["name"]: r for r in agree.check("tests/c/globals.c", str(ROOT), change=table)}
        self.assertGreater(rows["lookup"]["differ"], 0)
        rows = {r["name"]: r for r in agree.check("tests/c/globals.c", str(ROOT), change=unsaved)}
        self.assertGreater(rows["add_counter"]["differ"], 0)


@unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and evaluator")
class SwitchAndCopies(unittest.TestCase):
    """A switch is a chain of tests that falls through; a struct assigned whole is copied byte for byte."""

    def test_they_answer_as_the_compiled_originals_do(self):
        rows = {r["name"]: r for r in agree.check("tests/c/switch.c", str(ROOT))}
        for name in ("kind_of", "fall", "in_loop", "negative", "copy_pair", "swap_pairs"):
            self.assertEqual((rows[name]["agree"], rows[name]["differ"]), (24, 0), name)

    def test_planted_defects_are_seen(self):
        import re

        def label(text):   # case 1 made case 9
            return re.sub(r"\(prim equal (v\d+) \(1 : UInt64\) : Bool\)", r"(prim equal \1 (9 : UInt64) : Bool)", text) if "k_kind_of_u0" in text else text

        def shifted(text):  # the second piece of the copy read from 4 bytes in, not 8
            return re.sub(r"\(kAdd (\w+) \(8 : UInt64\)\)", r"(kAdd \1 (4 : UInt64))", text, count=1) if "k_copy_pair_u0" in text else text
        for change, name in ((label, "kind_of"), (shifted, "copy_pair")):
            rows = {r["name"]: r for r in agree.check("tests/c/switch.c", str(ROOT), change=change)}
            self.assertGreater(rows[name]["differ"], 0, name)


@unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and evaluator")
class Gotos(unittest.TestCase):
    """A jump forward is what follows its label, run from the jump; a jump back is refused, never guessed."""

    def test_they_answer_as_the_compiled_originals_do(self):
        rows = {r["name"]: r for r in agree.check("tests/c/gotos.c", str(ROOT))}
        for name in ("checked", "unwind", "find", "skip"):
            self.assertEqual((rows[name]["agree"], rows[name]["differ"]), (24, 0), name)

    def test_a_jump_back_is_refused_at_the_jump(self):
        unit, nodes = modelled.load("clang", list(lift.DIALECT), "tests/c/gotos.c", str(ROOT))
        node = next(n for n in nodes if n["name"] == "again")
        with self.assertRaises(modelled.Refuse) as caught:
            modelled.emit(unit, node)
        self.assertEqual((caught.exception.cause, caught.exception.detail), ("goto", "a jump back"))

    def test_planted_defects_are_seen(self):
        def other_exit(text):   # skip: what follows the label multiplies by 5, not 3
            return text.replace("(3 : UInt64)", "(5 : UInt64)") if "k_skip_u0" in text else text

        def lost_write(text):   # unwind: the undo exit's store of 0 stores 1
            return re.sub(r"\(kStore4 (\w+) (\w+) \(0 : UInt64\)\)", r"(kStore4 \1 \2 (1 : UInt64))", text) if "k_unwind_u0" in text else text
        import re
        for change, name in ((other_exit, "skip"), (lost_write, "unwind")):
            rows = {r["name"]: r for r in agree.check("tests/c/gotos.c", str(ROOT), change=change)}
            self.assertGreater(rows[name]["differ"], 0, name)


class Pointers(unittest.TestCase):
    """A call through a pointer is the other lane's kCall: the callbacks map gives a stand-in taken to write nothing."""

    def test_the_form_and_its_note(self):
        unit, nodes = modelled.load("clang", list(lift.DIALECT), "tests/c/pointers.c", str(ROOT))
        for n in nodes:
            name, text, widths = modelled.emit(unit, n)
            self.assertIn("(kCall callbacks ", text, n["name"])
            self.assertNotIn("imports", text)   # not a boundary: memory is taken as unchanged
            r = modelled.record(unit, n, name, text, widths)
            self.assertTrue(r["indirect"])
            self.assertEqual(r["notes"], ["a call through a pointer; the stand-in is taken to write nothing"])


@unittest.skipUnless(agree.tools() and os.environ.get("UORC_LEXLEAN"), "UORC_LEXLEAN is not set: lexlean check is not run here")
class Checked(unittest.TestCase):
    """Each test file's models, in the other lane's module and project, pass lexlean check (run inside WSL on Windows)."""

    def test_each_file_passes_lexlean_check(self):
        import shutil
        import subprocess
        import tempfile
        lane = pathlib.Path(os.environ["UORC_MODELLED"])
        for name in ("memory", "calls", "frame", "loops", "exprs", "globals", "switch", "pointers", "gotos"):
            with self.subTest(name), tempfile.TemporaryDirectory() as tmp:
                project = pathlib.Path(tmp) / "project"
                shutil.copytree(lane / "project", project, ignore=shutil.ignore_patterns(".lexlean", ".lake", "src"))
                (project / "src").mkdir()
                unit, functions = modelled.load("clang", list(lift.DIALECT), f"tests/c/{name}.c", str(ROOT))
                body = pathlib.Path(tmp) / "body.lex"
                texts = []
                for f in functions:
                    try:
                        texts.append(modelled.emit(unit, f)[1] + "\n")
                    except modelled.Refuse:
                        pass   # a refused function has no text to check
                body.write_text("".join(texts), encoding="utf-8", newline="\n")
                subprocess.run([sys.executable, str(lane / "module.py"), str(project / "src" / "Lifted.lex.tex"), str(body)],
                               check=True, env={**os.environ, "MODELLED_BOUNDARY": "1"})
                if sys.platform == "win32":
                    path = subprocess.run(["wsl", "-e", "wslpath", "-a", str(project).replace("\\", "/")], capture_output=True,
                                          text=True, check=True).stdout.strip()
                    run = subprocess.run(["wsl", "-e", "bash", "-lc", f"cd '{path}' && lexlean check"], capture_output=True, text=True)
                else:
                    run = subprocess.run(["lexlean", "check"], cwd=project, capture_output=True, text=True)
                self.assertEqual(run.returncode, 0, (run.stdout + run.stderr)[:800])
