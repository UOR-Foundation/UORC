"""The signature table states what the C under tests/c says, under its own compile command (UC-11)."""
import io
import json
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from uorc import signatures  # noqa: E402

C = str(ROOT / "tests" / "c")


def table(*argv):
    out = io.BytesIO()
    code = signatures.main(list(argv), out)
    return code, out.getvalue()


class Signatures(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.code, cls.bytes = table("--cmd", C + "/shapes.o.cmd", "--root", C, "--layouts")
        rows = [json.loads(line) for line in cls.bytes.decode().splitlines()]
        cls.unit = rows[0]
        cls.fn = {r["name"]: r for r in rows if r["row"] == "function"}
        cls.st = {r["name"]: r for r in rows if r["row"] == "struct"}

    def test_the_command_file_is_read_and_its_products_dropped(self):
        compiler, flags, source = signatures.read_command(C + "/shapes.o.cmd")
        self.assertEqual((compiler, source), ("clang", "shapes.c"))
        self.assertEqual(flags, ["-std=gnu11", "-fwrapv", "-DSCALE=3", '-DNAME="shapes"', "-I."])

    def test_the_data_model_is_read_from_the_compiler(self):
        self.assertEqual(self.code, 0)
        self.assertEqual(self.unit["data_model"], {"short": 16, "int": 32, "long": 64, "long_long": 64, "pointer": 64, "char_signed": True})

    def test_every_definition_has_one_row_in_a_stable_order(self):
        self.assertEqual(list(self.fn), ["length_of", "scaled", "point_sum", "make_point", "next_colour", "bump", "bytes_of", "sign_of"])
        self.assertEqual(table("--cmd", C + "/shapes.o.cmd", "--root", C, "--layouts")[1], self.bytes)

    def test_names_types_widths_and_signedness(self):
        scaled = self.fn["scaled"]
        self.assertTrue(scaled["static"] and scaled["in_main_file"])
        self.assertEqual((scaled["result"]["c_type"], scaled["result"]["canonical"], scaled["result"]["bits"], scaled["result"]["signed"]), ("u32", "unsigned int", 32, False))
        self.assertEqual(self.fn["sign_of"]["result"]["signed"], True)
        self.assertEqual(self.fn["sign_of"]["result"]["bits"], 8)
        self.assertFalse(self.fn["sign_of"]["in_main_file"])
        self.assertEqual([p["name"] for p in self.fn["make_point"]["params"]], ["x", "y"])
        self.assertTrue(self.fn["bump"]["variadic"])
        self.assertEqual(self.fn["bump"]["params"][2]["kind"], "function-pointer")

    def test_pointers_name_what_they_point_to(self):
        text = self.fn["length_of"]["params"][0]
        self.assertEqual((text["kind"], text["bits"], text["pointee_const"], text["pointee"]["canonical"], text["pointee"]["signed"]), ("pointer", 64, True, "char", True))
        p, f = self.fn["point_sum"]["params"]
        self.assertEqual((p["pointee"]["canonical"], p["pointee_const"], f["pointee"]["canonical"], f["pointee_const"]), ("struct point", True, "struct flags", False))
        self.assertEqual(self.fn["bump"]["params"][0]["pointee"]["canonical"], "struct counter_t")

    def test_what_clang_does_not_state_is_null(self):
        self.assertIsNone(self.fn["next_colour"]["result"]["bits"])
        self.assertEqual(self.fn["next_colour"]["result"]["kind"], "enum")

    def test_layouts_of_the_structs_the_signatures_mention(self):
        self.assertEqual(sorted(self.st), ["struct counter_t", "struct flags", "struct point", "union word"])
        self.assertEqual(self.unit["structs_without_layout"], [])
        flags = {f["name"]: f for f in self.st["struct flags"]["fields"]}
        self.assertEqual((flags["level"]["offset_bits"], flags["level"]["bits"], flags["level"]["bit_field"]), (1, 3, True))
        self.assertEqual((flags["origin.y"]["offset_bits"], flags["origin.y"]["bits"], flags["origin.y"]["signed"], flags["origin.y"]["depth"]), (160, 16, True, 2))
        self.assertEqual((flags["label"]["offset_bits"], flags["label"]["kind"]), (192, "pointer"))
        self.assertEqual(self.st["struct flags"]["size_bits"], 256)
        self.assertEqual(self.fn["make_point"]["result"]["bits"], 64)

    def test_a_file_clang_refuses_is_refused_with_no_rows(self):
        code, out = table("--root", C, "shapes.c")
        self.assertEqual((code, out), (1, b""))

    def test_files_are_paths_from_the_root_and_name_their_unit(self):
        self.assertEqual((self.fn["sign_of"]["file"], self.fn["sign_of"]["unit"]), ("shapes.h", "shapes.c"))
        self.assertEqual((self.fn["scaled"]["file"], self.fn["scaled"]["unit"]), ("shapes.c", "shapes.c"))

    def test_many_units_each_get_a_table_and_a_summary_row(self):
        import tempfile
        with tempfile.TemporaryDirectory() as out:
            missing = str(pathlib.Path(out) / "none.o.cmd")
            pathlib.Path(missing).write_text("savedcmd_none.o := clang -c -o none.o none.c\n")
            code, _ = table("--cmd", C + "/shapes.o.cmd", "--cmd", missing, "--root", C, "--out", out, "--layouts")
            summary = [json.loads(line) for line in (pathlib.Path(out) / "summary.jsonl").read_text().splitlines()]
            self.assertEqual(code, 1)
            self.assertEqual([(r["ok"], r.get("functions")) for r in summary], [(True, 8), (False, None)])
            self.assertEqual((pathlib.Path(out) / "shapes.c.sig.jsonl").read_bytes(), self.bytes)
        self.assertEqual(table("--cmd", "a.cmd", "--cmd", "b.cmd")[0], 64)

    def test_declared_mode_does_not_claim_a_body(self):
        code, out = table("--root", C, "shapes.c", "--declared", "--", "-DSCALE=3")
        rows = [json.loads(line) for line in out.decode().splitlines()]
        self.assertEqual(code, 0)
        self.assertEqual(rows[0]["bodies"], "skipped")
        self.assertTrue(all(r["defined"] is None for r in rows[1:]))


class OddShapes(unittest.TestCase):
    """The shapes a large project has and a small test does not: found by the first run on one."""

    @classmethod
    def setUpClass(cls):
        cls.code, out = table("--root", C, "odd.c", "--layouts")
        rows = [json.loads(line) for line in out.decode().splitlines()]
        cls.fn = {r["name"]: r for r in rows if r["row"] == "function"}
        cls.st = {r["name"]: r for r in rows if r["row"] == "struct"}

    def test_unnamed_and_zero_width_bit_fields_and_anonymous_members(self):
        self.assertEqual(self.code, 0)
        fields = [(f["name"], f["depth"], f["offset_bits"], f["bits"], f["bit_field"], f["kind"]) for f in self.st["struct packed_bits"]["fields"]]
        self.assertEqual(fields, [("low", 1, 0, 3, True, "int"), ("", 1, 3, 5, True, "int"), ("", 1, 32, 0, True, "int"),
                                  ("wide", 1, 64, 64, False, "int"), ("", 1, 128, None, False, "union"),
                                  ("inner", 2, 128, 32, False, "int"), ("raw", 2, 128, None, False, "array")])

    def test_functions_a_macro_defines_and_two_on_one_line(self):
        self.assertEqual([(n, self.fn[n]["line"], self.fn[n]["static"]) for n in ("low_get", "low_set")], [("low_get", 19, True), ("low_set", 19, True)])
        self.assertEqual((self.fn["tail_line"]["line"], self.fn["same_line"]["line"]), (41, 41))
        self.assertEqual(self.fn["old_style"]["line"], 23)

    def test_a_result_clang_does_not_resolve_is_other_not_a_guess(self):
        for name in ("typed_by_expression", "pick_callback"):
            self.assertEqual((self.fn[name]["result"]["kind"], self.fn[name]["result"]["bits"]), ("other", None))

    def test_a_defect_of_the_tool_is_a_refusal_that_names_no_text_of_the_unit(self):
        real = signatures.table
        signatures.table = lambda *a, **k: {}["secret_name_from_the_unit"]
        try:
            with self.assertRaises(signatures.Refused) as caught:
                signatures.unit_rows(None, "odd.c", [], C, False, False)
        finally:
            signatures.table = real
        self.assertRegex(str(caught.exception), r"^internal: KeyError at test_signatures\.py:\d+ in <lambda>$")

    def test_places_are_read_without_walking_bodies(self):
        places = signatures.Places()
        places.after('{"loc": {"file": "a.c", "line": 3}, "x": {"includedFrom": {\n "file": "b.c"}, "line": 9}}')
        self.assertEqual((places.file, places.line), ("a.c", 9))


if __name__ == "__main__":
    unittest.main()
