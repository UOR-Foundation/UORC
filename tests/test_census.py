"""The register of a large project: every cause per function, and the ranked queue. All C here was written for UORC."""
import io
import json
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from uorc import census  # noqa: E402


def run(*argv, command=census.main):
    out = io.BytesIO()
    code = command(list(argv), out)
    return code, [json.loads(line) for line in out.getvalue().decode().splitlines()]


class Register(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.code, rows = run("--root", str(ROOT), "fixtures/refused.c")
        cls.fn = {r["name"]: r for r in rows if r["row"] == "function"}
        cls.rows = rows

    def test_every_cause_is_listed_not_only_the_first(self):
        self.assertEqual(self.code, 0)
        self.assertEqual(self.fn["half"]["causes"], ["conversion: IntegralToFloating", "division by a variable", "float"])
        self.assertEqual(self.fn["load"]["causes"], ["pointer parameter", "read or write through a pointer"])
        self.assertEqual(self.fn["sum_to"]["causes"], ["loop"])

    def test_a_direct_call_is_a_boundary_and_not_a_cause(self):
        for name in ("report", "twice_sum"):
            self.assertEqual((self.fn[name]["verdict"], self.fn[name]["causes"], self.fn[name]["direct_calls"]), ("translated", [], 1))

    def test_the_queue_ranks_by_what_a_family_alone_stops(self):
        total = next(r for r in self.rows if r["row"] == "total")
        self.assertEqual((total["functions"], total["translated"], total["refused"]), (10, 2, 8))
        families = [(r["family"], r["functions"], r["alone"]) for r in self.rows if r["row"] == "family"]
        self.assertEqual(families[0], ("memory: pointers, structs, globals", 3, 3))
        self.assertIn(("division or shift by a variable", 3, 2), families)
        self.assertIn(("float", 1, 0), families)
        self.assertEqual(sum(alone for _, _, alone in families), 7)   # `half` needs two families

    def test_rows_carry_no_text_of_the_source_and_a_key_in_store_form(self):
        for r in self.fn.values():
            self.assertEqual(set(r), {"row", "name", "file", "unit", "line", "kappa", "verdict", "causes", "direct_calls", "modelled", "modelled_stop"})
            self.assertRegex(r["kappa"], r"^blake3:[0-9a-f]{64}$")
            self.assertEqual((r["file"], r["unit"]), ("fixtures/refused.c", "fixtures/refused.c"))

    def test_the_second_emitter_is_counted_with_the_first_thing_that_stops_it(self):
        total = next(r for r in self.rows if r["row"] == "total")
        self.assertEqual(total["modelled"], 3)   # load, divide and shift_by: memory, and what C leaves undefined as no claim
        self.assertEqual((self.fn["load"]["modelled"], self.fn["sum_to"]["modelled_stop"], self.fn["report"]["modelled_stop"]), (True, "loop", "call"))
        stops = {r["cause"]: r["functions"] for r in self.rows if r["row"] == "modelled_stop"}
        self.assertEqual(stops, {"call": 2, "float": 1, "global variable": 1, "loop": 1, "struct or union value": 1, "switch": 1})

    def test_what_the_translator_admits_here_is_what_the_lift_lifts(self):
        code, rows = run("--root", str(ROOT), "fixtures/arith.c")
        total = next(r for r in rows if r["row"] == "total")
        self.assertEqual((code, total["functions"], total["translated"]), (0, 17, 17))

    def test_odd_shapes_are_causes_and_never_a_crash(self):
        code, rows = run("--root", str(ROOT / "tests/c"), "odd.c")
        fn = {r["name"]: r for r in rows if r["row"] == "function"}
        self.assertEqual(code, 0)
        self.assertIn("call through a pointer", fn["typed_by_expression"]["causes"])
        self.assertIn("function address as a value", fn["pick_callback"]["causes"])
        self.assertEqual(fn["low_set"]["causes"], ["no result", "pointer parameter", "read or write through a pointer"])

    def test_many_units_by_their_compile_commands_and_the_merged_queue(self):
        with tempfile.TemporaryDirectory() as tmp:
            code, _ = run("--cmd", str(ROOT / "tests/c/.shapes.o.cmd") if (ROOT / "tests/c/.shapes.o.cmd").exists() else str(ROOT / "tests/c/shapes.o.cmd"),
                          "--root", str(ROOT / "tests/c"), "--out", tmp)
            self.assertEqual(code, 0)
            summary = [json.loads(x) for x in (pathlib.Path(tmp) / "summary.jsonl").read_text().splitlines()]
            self.assertEqual((summary[0]["ok"], summary[0]["source"]), (True, "shapes.c"))
            code, merged = run(tmp, command=census.merge)
            self.assertEqual(merged, [json.loads(x) for x in (pathlib.Path(tmp) / "queue.jsonl").read_text().splitlines()])

    def test_a_unit_that_does_not_compile_is_refused_with_exit_1(self):
        code, rows = run("--root", str(ROOT / "tests/c"), "shapes.c")
        self.assertEqual((code, rows[0]["functions"]), (1, 0))


if __name__ == "__main__":
    unittest.main()
