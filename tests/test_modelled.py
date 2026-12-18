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
        self.assertEqual((sum(r["differ"] for r in rows), sum(r["agree"] for r in rows)), (0, 144))
        checked = next(r for r in rows if r["name"] == "checked")   # report is only declared: a stand-in answers for it
        self.assertEqual((checked["no_claim"], checked["stubbed"], checked["stood"]), (0, 0, 8))

    def test_planted_defects_in_calls_are_seen(self):
        def swapped(text):   # the second call's two integer arguments swapped
            return text.replace("m4 r0 v6 v7", "m4 r0 v7 v6") if "k_put_twice_u0" in text else text

        def stale(text):     # the result read from the memory before the second call
            return text.replace("(kLoad4 m9 r0)", "(kLoad4 m4 r0)") if "k_put_twice_u0" in text else text

        for change, name in ((swapped, "put_twice"), (stale, "put_twice")):
            rows = {r["name"]: r for r in agree.check("tests/c/calls.c", str(ROOT), change=change)}
            self.assertGreater(rows[name]["differ"], 0, change.__name__)

    def test_a_bool_in_memory_holds_only_0_or_1(self):
        # a member, an array's element, a pointed-to bool and a global: C gives a _Bool byte of 2 no meaning
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            (pathlib.Path(tmp) / "kept.c").write_text(
                "struct inner { _Bool q; int z; };\n"
                "struct kept { int a; _Bool on; _Bool three[3]; struct inner two[2]; };\n"
                "static _Bool armed;\n\n"
                "int member(struct kept *k)\n{\n\treturn k->on + k->three[2] + k->two[1].q;\n}\n\n"
                "int pointed(_Bool *b)\n{\n\treturn b[0] + b[5];\n}\n\n"
                "int global(int x)\n{\n\treturn armed ? x : 7;\n}\n\n"
                "void arm(int x)\n{\n\tarmed = x;\n}\n", encoding="utf-8")
            calls = []
            rows = {r["name"]: r for r in agree.check("kept.c", tmp, seen=calls)}
        for name in ("member", "pointed", "global"):
            with self.subTest(name):
                self.assertEqual((rows[name]["verdict"], rows[name]["differ"]), ("emitted", 0))
                self.assertGreater(rows[name]["agree"], 0)
        self.assertEqual({c["before"][i] for c in calls if c["function"] == "member" for i in (4, 7, 16)}, {0, 1})   # both are tried
        self.assertGreater(max(c["before"][0] for c in calls if c["function"] == "member"), 1)   # and no other byte is narrowed

    def test_a_bool_behind_a_pointer_with_no_type_is_no_claim_when_it_is_not_0_or_1(self):
        # the sampler cannot keep a byte to 0 or 1 where the pointer's type does not say it is a _Bool
        rows = self.judged("struct opaque { long h; _Bool on; int n; };\n\n"
                           "int behind(void *p)\n{\n\tstruct opaque *o = p;\n\n\treturn o->on ? o->n : 7;\n}\n")
        self.assertEqual((rows["behind"]["verdict"], rows["behind"]["differ"]), ("emitted", 0))
        self.assertGreater(rows["behind"]["no_claim"], 0)

    def test_a_function_declared_through_a_typedef_of_its_type_keeps_its_result_width(self):
        rows = self.judged("typedef int count_fn(const unsigned int *);\nextern count_fn count_of;\n\n"
                           "int count_of(const unsigned int *p)\n{\n\treturn *p;\n}\n")
        self.assertEqual((rows["count_of"]["verdict"], rows["count_of"]["differ"], rows["count_of"]["agree"]), ("emitted", 0, 24))

    def test_an_increment_in_a_locals_initializer_is_kept(self):
        rows = self.judged("int second(const int *p)\n{\n\tint a = *p++;\n\n\treturn a - *p;\n}\n")
        self.assertEqual((rows["second"]["verdict"], rows["second"]["differ"], rows["second"]["agree"]), ("emitted", 0, 24))

    def test_a_callee_that_writes_over_the_harness_is_not_believed(self):
        # among the samples of n are 2^64 - 1 and 2^64 - 2: memcpy may return from them, having written far past the arena
        rows = self.judged("void *memcpy(void *to, const void *from, unsigned long n);\n"
                           "struct part { unsigned long count; unsigned char bytes[64]; };\n\n"
                           "void append(struct part *p, const unsigned char *from, unsigned long n)\n{\n"
                           "\tmemcpy(&p->bytes[p->count % 64], from, n);\n\tp->count += n;\n}\n")
        self.assertEqual((rows["append"]["verdict"], rows["append"]["differ"]), ("emitted", 0))
        self.assertGreater(rows["append"]["agree"], 0)

    def test_the_functions_own_name_as_an_argument_is_recorded(self):
        rows = self.judged("__attribute__((noinline)) static int trace(int line, const char *name)\n{\n\treturn line + name[0];\n}\n\n"
                           "int traced(int x)\n{\n\treturn trace(x, __func__);\n}\n")
        self.assertEqual((rows["traced"]["differ"], rows["traced"]["agree"]), (0, 24))

    def test_a_register_local_passed_to_a_callee(self):
        rows = self.judged("__attribute__((noinline)) static int first(const int *p)\n{\n\treturn p[0];\n}\n\n"
                           "int through(const int *p)\n{\n\tregister const int *q = p;\n\n\treturn first(q);\n}\n")
        self.assertEqual((rows["through"]["differ"], rows["through"]["agree"]), (0, 24))

    def test_two_local_structs_of_one_name_are_refused_not_guessed(self):
        text = ("__attribute__((noinline)) static int use(int *p)\n{\n\treturn p[0];\n}\n\n"
                "int wide(int x)\n{\n\tstruct rec { int a; long b[3]; } r = { .a = x };\n\n\treturn use(&r.a) + sizeof(r);\n}\n\n"
                "int narrow(int x)\n{\n\tstruct rec { int a; } r = { .a = x };\n\n\treturn use(&r.a);\n}\n")
        rows = self.judged(text)
        for name in ("wide", "narrow"):
            self.assertNotEqual(rows[name]["verdict"], "emitted", name)

    def test_a_callees_own_calls_are_not_recorded(self):
        # log is given a pointer whose length nothing states, which no record can hold; only middle calls it, and outer asks middle alone
        rows = self.judged("__attribute__((noinline)) static int log(const char *s)\n{\n\treturn *s != 0;\n}\n\n"
                           "__attribute__((noinline)) static int middle(int x)\n{\n\tchar *s = (char *)&x;\n\n\treturn log(s) + x;\n}\n\n"
                           "int outer(int x)\n{\n\treturn middle(x) * 2;\n}\n")
        self.assertEqual((rows["outer"]["differ"], rows["outer"]["agree"]), (0, 24))

    def test_a_callee_given_a_struct_over_4096_bytes_is_recorded_whole(self):
        rows = self.judged("struct big { int n[1500]; };\nstatic struct big held;\n\n"
                           "__attribute__((noinline)) static struct big *where(void)\n{\n\treturn &held;\n}\n\n"
                           "__attribute__((noinline)) static void put(struct big *b, int at, int x)\n{\n\tb->n[at & 1023] += x;\n}\n\n"
                           "void put_held(int at, int x)\n{\n\tput(where(), at, x);\n}\n")
        self.assertEqual((rows["put_held"]["verdict"], rows["put_held"]["differ"]), ("emitted", 0))

    def test_frames_agree_and_a_read_before_a_write_is_no_claim(self):
        rows = {r["name"]: r for r in agree.check("tests/c/frame.c", str(ROOT))}
        self.assertEqual(sum(r["differ"] for r in rows.values()), 0)
        for name in ("pick3", "swap_sum", "via_pointer", "zeroed", "bump_parameter", "pair_first"):
            self.assertEqual(rows[name]["agree"], 24, name)
        self.assertGreater(rows["half_set"]["no_claim"], 0)    # a[1] read before it is set
        self.assertEqual(rows["twice"]["agree"], 24)          # a callee given the frame's address: matched by the bytes behind it
        self.assertEqual(rows["byte_buffer"]["agree"], 24)    # a byte pointer into a local array: spanned to the array's end
        self.assertGreater(rows["sum_filled"]["agree"], 12)   # an out-array never written by the caller: both left it unset

    def judged(self, text, **kw):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:   # written here, not in a folder every function of which is counted
            (pathlib.Path(tmp) / "judged.c").write_text(text, encoding="utf-8")
            return {r["name"]: r for r in agree.check("judged.c", tmp, **kw)}

    def test_one_question_answered_two_ways_is_no_claim(self):
        rows = self.judged("__attribute__((noinline)) static unsigned int step(unsigned int *p)\n{\n\t*p = *p * 3 + 1;\n\treturn *p;\n}\n\n"
                           "unsigned int twice(unsigned int *p)\n{\n\tstep(p);\n\treturn step(p);\n}\n\n"
                           "unsigned int once(unsigned int *p)\n{\n\treturn step(p);\n}\n")
        self.assertEqual((rows["twice"]["agree"], rows["twice"]["differ"]), (0, 0))
        self.assertGreater(rows["twice"]["no_claim"], 0)
        self.assertGreater(rows["once"]["agree"], 0)

    def test_a_stored_address_the_model_made_is_no_claim(self):
        text = ("static const int table[3] = { 4, 5, 6 };\nconst int *held;\nint *kept;\n\n"
                "int hold(int x)\n{\n\theld = table;\n\treturn x + 1234567;\n}\n\n"
                "int keep(int x)\n{\n\tint here = x;\n\tkept = &here;\n\treturn here;\n}\n")
        rows = self.judged(text)
        for name in ("hold", "keep"):
            self.assertEqual((rows[name]["verdict"], rows[name]["differ"]), ("emitted", 0), name)
            self.assertGreater(rows[name]["no_claim"], 0, name)
        rows = self.judged(text, change=lambda t: t.replace("(1234567 : UInt64)", "(1234568 : UInt64)"))   # the planted defect
        self.assertGreater(rows["hold"]["differ"], 0)   # a wrong value beside the address is still seen

    PLACES = ("int ask(int n, int *out);\nint find(int n, int **out);\n"
              "int asked(int n)\n{\n\tint got;\n\n\task(n, &got);\n\treturn got + 1234567;\n}\n"
              "int found(int n)\n{\n\tint *got;\n\n\tfind(n, &got);\n\treturn got ? n : 5;\n}\n")

    def test_a_place_the_caller_never_set_is_filled_by_the_stand_in(self):
        rows = self.counted(self.PLACES)
        self.assertGreater(rows["asked"]["agree"], 12)
        self.assertEqual(rows["found"]["agree"], 24)   # also where a byte of the pointer left is like the mark it lies on
        many = self.judged(self.PLACES, vectors=2000)["found"]   # without that, a few of so many calls make no claim
        self.assertEqual((many["agree"], many["no_claim"]), (2000, 0))
        rows = self.judged(self.PLACES, change=lambda t: t.replace("(1234567 : UInt64)", "(1234568 : UInt64)"))   # the planted defect
        self.assertGreater(rows["asked"]["differ"], 12)

    def test_a_byte_only_one_side_set_is_no_claim(self):
        asked = agree.Imp("imp:f:stub:*____05,0,0,0,0,0:a0+0=0708:9")
        self.assertEqual(asked.args[0], [None, None, 5])

        def answer(memory):
            call = agree.imports_for([asked], [0] * 6, [("f", 1, None)])[modelled.import_id("f")](memory)
            for a in (100, 0, 0, 0, 0, 0):
                call = call(a)
            return call
        self.assertEqual(answer({102: 5}), ("Option.some", ("Ran.returned", {100: 7, 101: 8, 102: 5}, 9)))
        self.assertEqual(answer({100: 0, 102: 5}), ("Option.none",))   # the model set what the original did not
        self.assertEqual(answer({}), ("Option.none",))                 # the original set what the model did not
        self.assertEqual(answer({102: 6}), ("Option.some", ("Ran.trapped",)))

    def test_returned_text_is_compared_by_its_bytes(self):
        text = "const char *parity(int n)\n{\n\treturn n & 1 ? \"odd\" : \"even\";\n}\n"
        self.assertEqual(self.counted(text)["parity"]["agree"], 24)
        rows = self.judged(text, change=lambda t: t.replace("(6579311 : UInt64)", "(6579310 : UInt64)"))   # "odd" misspelled
        self.assertGreater(rows["parity"]["differ"], 0)

    def test_text_a_caller_chose_is_recorded_by_its_bytes(self):
        text = ("int put_text(char *to, const char *form, ...);\n"
                "int show(char *to, int n)\n{\n\tconst char *where = \"low\";\n\n\tif (n & 1)\n\t\twhere = \"top\";\n\treturn put_text(to, \"%s\\n\", where);\n}\n")
        self.assertEqual(self.counted(text)["show"]["agree"], 24)
        rows = self.judged(text, change=lambda t: t.replace("(7368564 : UInt64)", "(7368565 : UInt64)"))   # "top" misspelled
        self.assertGreater(rows["show"]["differ"], 0)

    BACK = "void let_go(const void *);\nvoid argv_free(char **argv)\n{\n\targv--;\n\tlet_go(argv[0]);\n\tlet_go(argv);\n}\n"

    def test_a_pointer_the_function_moves_back_from_has_memory_in_front(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            rows = self.judged(self.BACK, calls=tmp)
            lines = (pathlib.Path(tmp) / "argv_free.calls").read_text().splitlines()
        self.assertEqual(rows["argv_free"]["agree"], 24)
        self.assertTrue(all(len(next(w for w in ln.split() if w.startswith("pre:")).split(":")[2]) == 2 * agree.AHEAD for ln in lines))
        rows = self.judged(self.BACK, change=lambda t: t.replace("(kSub r0 (8 : UInt64))", "(kSub r0 (16 : UInt64))"))
        self.assertEqual(rows["argv_free"]["differ"], 24)

    HANDED = ("struct frame { unsigned long ip; };\n"
              "int walk(int (*visit)(void *, unsigned long), void *cookie, struct frame *regs)\n{\n\tif (!visit(cookie, regs->ip))\n\t\treturn 7;\n\treturn 3;\n}\n")

    def test_a_function_handed_as_an_argument_is_a_stand_in_whose_first_call_is_recorded(self):
        """arch_stack_walk is handed the function it reports to: with sample memory for it, every call crashed. The stand-in
        answers 0 or 1 by the call's number, and the record is the one the other lane's driver answers its model from."""
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            rows = self.judged(self.HANDED, calls=tmp)
            lines = (pathlib.Path(tmp) / "walk.calls").read_text().splitlines()
        self.assertEqual((len(lines), rows["walk"]["crashed"]), (24, 0))
        self.assertEqual(rows["walk"]["no_claim"], 24)   # this checker gives its model no stand-in; the compiled driver does
        for seed, line in enumerate(lines):
            words = line.split()
            regs = [int(r, 16) for r in words[6].split(",")]
            self.assertEqual(regs[0], agree.THROUGH + 2 * agree.THROUGH_STEP)   # the stand-in that takes two
            there = agree.through_window(regs[0]).hex()
            self.assertEqual(words[7], there + ">" + there)
            self.assertIn(regs[0].to_bytes(8, "little").hex(), there)   # the driver finds the address in the window
            ip = int.from_bytes(bytes.fromhex(words[9][:16]), "little")
            self.assertIn(f"call:{regs[1]:x},{ip:x},0>{seed & 1:x}", words)
            self.assertEqual(words[4], "3" if seed & 1 else "7")

    PASSED_ON = ("int each(int (*visit)(void *, unsigned long), void *cookie);\n"
                 "int all(int (*visit)(void *, unsigned long), void *cookie)\n{\n\treturn each(visit, cookie) + 1;\n}\n")

    def test_a_stand_in_passed_on_to_a_callee_is_recorded_by_its_value(self):
        """lib/bsearch.c hands the function it is given to a callee. Recorded by the bytes behind it, the record had no
        window for them and every call was no claim; the model has the same address, so the value is the record."""
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            rows = self.judged(self.PASSED_ON, calls=tmp)
            lines = (pathlib.Path(tmp) / "all.calls").read_text().splitlines()
        self.assertEqual((rows["all"]["agree"], rows["all"]["no_claim"]), (24, 0))
        at = agree.THROUGH + 2 * agree.THROUGH_STEP
        self.assertTrue(all(any(w.startswith(f"imp:each:stub:{at:x},") for w in line.split()) for line in lines))

    def test_a_function_of_narrow_parameters_is_handed_no_stand_in(self):
        unit, nodes = modelled.load("clang", list(lift.DIALECT), "tests/c/pointers.c", str(ROOT))
        parms = {n["name"]: [p for p in n["inner"] if p.get("kind") == "ParmVarDecl"] for n in nodes}
        self.assertEqual([agree.handed(unit, parms["apply"][0]), agree.handed(unit, parms["apply_star"][0])], [None, None])   # an int leaves half its register unset

    LISTS = ("struct range { struct range *next; };\nstruct range *lists[2];\nvoid drop(struct range *);\n"
             "void drop_all(void)\n{\n\tfor (int i = 0; i < 2; i++) {\n\t\tstruct range *next = lists[i];\n\n\t\twhile (next) {\n\t\t\tstruct range *r = next;\n\n"
             "\t\t\tnext = r->next;\n\t\t\tdrop(r);\n\t\t}\n\t\tlists[i] = 0;\n\t}\n}\n")

    def test_a_list_in_a_global_is_empty_in_the_quiet_calls(self):
        row = self.counted(self.LISTS)["drop_all"]
        self.assertEqual((row["agree"], row["no_claim"], row["crashed"]), (6, 18, 18))

    def test_a_crash_is_counted_and_says_where(self):
        import collections
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            rows = self.judged("int *where;\nint read_it(void)\n{\n\treturn *where;\n}\nint plain(int n)\n{\n\treturn n ^ 1;\n}\n", calls=tmp)
            lines = (pathlib.Path(tmp) / "read_it.calls").read_text().splitlines()
        self.assertEqual((rows["read_it"]["crashed"], rows["read_it"]["no_claim"], rows["plain"]["crashed"]), (24, 24, 0))
        kinds = collections.Counter(w.split(":")[1] for ln in lines for w in ln.split() if w.startswith("fault:"))
        self.assertEqual(kinds, {"null": 6, "wild": 18})

    def test_no_sampled_pointer_leads_into_the_harness(self):
        # at 1016 in call 7 of the tenth function of a file: acpi_device_del called it, and the harness's own code ran
        for seed in range(3, 4000, 4):
            held = agree.fill(seed, 1024)
            self.assertFalse([i for i in range(0, 1024, 8) if 0x400000 <= int.from_bytes(bytes(held[i:i + 8]), "little") < 0x1000000], seed)
        self.assertEqual(int.from_bytes(bytes(agree.fill(9 * 24 + 7, 1024)[1016:]), "little"), 0x7F456700)

    def test_what_a_crash_printed_is_read(self):
        self.assertEqual([agree.fault_word(t) for t in (" fault:128:0 !stopped!11", "imp:f:real:0, fault:1:10 !stopped!11", " fault:2:401000 ",
                                                        " fault:1:7f0000001000 ", "!stopped!11")],
                         ["wild:0", "null:10", "denied:401000", "unmapped:7f0000001000", None])
        ended = agree.Crash("11")
        ended.fault = "null:8"
        line = agree.calls_line([4096 + 64], [(64, 4)], 4096, list(range(68)), None, None, ended)
        self.assertEqual(line.split()[4], "trap:segv")
        self.assertEqual(line.split()[-2:], [f"pre:1000:{bytes(range(64)).hex()}:{bytes(range(64)).hex()}", "fault:null:8"])

    # a program that helps the build has no -fno-delete-null-pointer-checks: the write below may be dropped, as it is
    # in yy_switch_to_buffer of scripts/kconfig, and the original then returns where the model writes
    SWITCH = ("struct buffer { int held; };\nstruct buffer **stack;\nint switched;\n"
              "void switch_to(struct buffer *to, int go)\n{\n\tif (!(go & 1)) {\n\t\tswitched = 1234567;\n\t\treturn;\n\t}\n"
              "\tif (!(stack ? stack[0] : 0)) {\n\t\tstack[0] = to;\n\t\tswitched = 1;\n\t}\n}\n")

    def under_flags(self, text, *more, **kw):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            (pathlib.Path(tmp) / "helper.c").write_text(text)
            return {r["name"]: r for r in agree.check("helper.c", tmp, compiler="clang", flags=["-std=gnu11", "-O2", *more], **kw)}

    def test_a_write_through_null_crashes_a_helper_program_and_claims_nothing(self):
        row = self.under_flags(self.SWITCH)["switch_to"]
        self.assertEqual(row["differ"], 0)
        self.assertGreater(row["agree"], 0)
        self.assertGreater(row["crashed"], 0)

    def test_a_local_the_kernel_would_fill_with_zeros_is_still_known_as_unset(self):
        # CONFIG_INIT_STACK_ALL_ZERO, which Linux takes by itself where clang has the flag
        text = "int ask(int *out);\nint asked(int n)\n{\n\tint v;\n\n\task(&v);\n\treturn v ^ n ^ 1234567;\n}\n"
        row = self.under_flags(text, "-ftrivial-auto-var-init=zero")["asked"]
        self.assertEqual((row["agree"], row["differ"]), (24, 0))
        row = self.under_flags(text, "-ftrivial-auto-var-init=zero", change=lambda t: t.replace("(1234567 : UInt64)", "(1234568 : UInt64)"))["asked"]
        self.assertEqual(row["differ"], 24)

    def test_the_gaps_of_a_struct_its_function_filled_in_hold_zeros(self):
        # as Linux builds it: virtio_transport_connect hands such a struct on
        text = ("struct info { char op; long at; char last; };\nint ready(int n);\nint send(struct info *info);\n"
                "int sent(int n)\n{\n\tint other[4], more;\n\tstruct info info = { .op = 3, .at = ready(n) };\n\n\treturn send(&info);\n}\n")
        row = self.under_flags(text, "-ftrivial-auto-var-init=zero")["sent"]
        self.assertEqual((row["agree"], row["differ"], row["no_claim"]), (24, 0, 0))

    def test_a_frames_own_address_handed_on_is_no_claim(self):
        # __bpf_prog_run32 hands on registers, one of which points at its stack
        row = self.under_flags("int run(long *regs);\nint self(int n)\n{\n\tlong regs[2];\n\n\tregs[0] = n;\n\tregs[1] = (long)&regs[0];\n\treturn run(regs);\n}\n")["self"]
        self.assertEqual((row["verdict"], row["agree"], row["differ"], row["no_claim"]), ("emitted", 0, 0, 24))

    def test_a_planted_defect_in_a_helper_program_is_seen(self):
        row = self.under_flags(self.SWITCH, change=lambda t: t.replace("(1234567 : UInt64)", "(1234568 : UInt64)"))["switch_to"]
        self.assertGreater(row["differ"], 0)

    def test_the_flag_is_added_only_where_the_unit_lacks_it(self):
        for flags, added in ((["-O2"], True), (["-O2", agree.NULL_KEPT], False), ([agree.NULL_KEPT, "-fdelete-null-pointer-checks"], True)):
            self.assertEqual((agree.null_kept_added(flags), agree.harness_flags(flags, "a/b.c").count(agree.NULL_KEPT)), (added, 1 + (len(flags) == 2 and added and agree.NULL_KEPT in flags)))

    def counted(self, text):
        """Each function's calls add up: the harness compiled, ran, and every call was read."""
        rows = self.judged(text)
        for name, row in rows.items():
            self.assertEqual((name, row["cause"], row["differ"], row["agree"] + row["no_claim"]), (name, None, 0, 24))
        return rows

    def test_a_callee_that_never_returns_is_recorded_by_its_type(self):
        rows = self.counted("void __attribute__((noreturn)) die(int code);\nvoid leave(int code)\n{\n\tdie(code);\n}\n"
                            "int next(int n)\n{\n\treturn n ^ 1;\n}\n")
        self.assertEqual((rows["leave"]["no_claim"], rows["next"]["agree"]), (24, 24))

    STANDS = ("int ask(int n);\n_Bool allowed(int n);\nvoid *find(int n);\nvoid tell(int n);\nvoid __attribute__((noreturn)) die(void);\n"
              "int number(int n)\n{\n\tint a = ask(n);\n\n\ttell(a);\n\treturn a < 0 ? n : a + 12345;\n}\n"
              "int yes(int n)\n{\n\treturn allowed(n) ? n ^ 1 : n ^ 2;\n}\n"
              "int none(int n)\n{\n\treturn find(n) ? 5 : n ^ 3;\n}\n"
              "int twice(int n)\n{\n\treturn ask(n) == ask(n) ? n ^ 4 : 9;\n}\n"
              "void leave(int n)\n{\n\tdie();\n}\n")

    def test_a_stand_in_answers_for_a_callee_with_no_body_here(self):
        rows = self.counted(self.STANDS)
        for name in ("number", "yes", "none", "twice"):
            self.assertEqual((name, rows[name]["agree"], rows[name]["stood"]), (name, 24, 24))
        self.assertEqual((rows["leave"]["no_claim"], rows["leave"]["stubbed"]), (24, 24))   # it never returns: nothing can answer for it

    def test_a_planted_defect_after_a_stand_in_answered_is_seen(self):
        for was, now, name in ((12345, 12346, "number"), (2, 10, "yes"), (3, 11, "none"), (4, 12, "twice")):
            rows = self.judged(self.STANDS, change=lambda t: t.replace(f"({was} : UInt64)", f"({now} : UInt64)") if f"k_{name}_u0" in t else t)
            self.assertGreater(rows[name]["differ"], 0, name)

    # hlt is for the kernel alone: in a program it ends the process, as a kernel helper's own instructions do
    CRASHES = ("static __attribute__((noinline)) int halt(int n)\n{\n\tint r;\n\n\t__asm__ volatile(\"hlt\" : \"=a\"(r) : \"D\"(n));\n\treturn r;\n}\n"
               "static __attribute__((noinline)) void lock(void)\n{\n\t__asm__ volatile(\"hlt\");\n}\n"
               "int after(int n)\n{\n\tint a = halt(n);\n\n\treturn a < 0 ? n : a + 12345;\n}\n"
               "int locked(int *p, int n)\n{\n\tlock();\n\t*p = n ^ 3;\n\treturn n ^ 5;\n}\n"
               "int own(int n)\n{\n\treturn *(volatile int *)(long)(halt(n) & 7);\n}\n")

    def test_a_stand_in_answers_for_a_callee_that_crashes(self):
        rows = self.judged(self.CRASHES)
        self.assertEqual({rows[name]["verdict"] for name in ("halt", "lock")}, {"refused"})   # inline assembly: only their callers have a model
        for name in ("after", "locked"):
            self.assertEqual((name, rows[name]["agree"], rows[name]["stood"]), (name, 24, 24))
        self.assertEqual((rows["own"]["agree"], rows["own"]["no_claim"]), (0, 24))   # the function itself crashes: still nothing to compare

    def test_a_planted_defect_after_a_crashing_callee_is_seen(self):
        for was, now, name in ((12345, 12346, "after"), (3, 11, "locked")):
            rows = self.judged(self.CRASHES, change=lambda t: t.replace(f"({was} : UInt64)", f"({now} : UInt64)") if f"k_{name}_u0" in t else t)
            self.assertGreater(rows[name]["differ"], 0, name)

    NOWHERE = ("struct inner { long a, b; };\nstruct held { long n; void *any; struct inner *in; };\nvoid drop(void *p);\nvoid take(long *p);\n"
               "long give(struct held *h)\n{\n\tdrop(h->any);\n\treturn h->n;\n}\n"
               "long deep(struct held *h)\n{\n\ttake(&h->in->b);\n\treturn h->n;\n}\n")

    def test_a_pointer_to_nothing_is_passed_on_by_its_value(self):
        # the sample memory holds any bytes, so a pointer read from it leads nowhere: its value is all there is to compare
        rows = self.counted(self.NOWHERE)
        self.assertEqual({name: row["agree"] for name, row in rows.items()}, {"give": 24, "deep": 24})

    def test_a_wrong_pointer_passed_on_is_seen(self):
        for was, now, name in ((8, 0, "give"), (16, 8, "deep")):
            rows = self.judged(self.NOWHERE, change=lambda t: t.replace(f"({was} : UInt64)", f"({now} : UInt64)") if f"k_{name}_u0" in t else t)
            self.assertGreater(rows[name]["differ"], 0, name)

    # what a recorder could not write down, or a call could not reach: a text beside another call, a global and what one
    # holds, a table behind a large struct, a callee that ends in an illegal instruction
    REACHED = ("struct none { };\nstruct pair { long a; void *lock; };\nstruct ops { void *before[90]; void *get; };\n"
               "struct device { char pad[1400]; struct ops *ops; char more[900]; };\nstruct request { struct device *dev; };\n"
               "const char *name(int n);\nvoid show(const char *fmt, const char *what);\nvoid drop(void *p);\nvoid enter(struct none *p);\n"
               "struct pair held;\nstruct none gate;\nstatic long table[4];\n"
               "int beside(int n)\n{\n\tshow(\"%s\", name(n));\n\treturn n ^ 1;\n}\n"
               "int release(int n)\n{\n\tdrop(held.lock);\n\treturn n ^ 1;\n}\n"
               "int placed(int n)\n{\n\tdrop(&table[2]);\n\treturn table[1] ? n ^ 1 : n;\n}\n"
               "int pass(int n)\n{\n\tenter(&gate);\n\treturn n ^ 1;\n}\n"
               "int can(struct request *r)\n{\n\treturn r->dev->ops->get ? 1 : -95;\n}\n"
               "static __attribute__((noinline)) int bug(int n)\n{\n\t__asm__ volatile(\"ud2\");\n\treturn n;\n}\n"
               "int past(int n)\n{\n\tint a = bug(n);\n\n\treturn a < 0 ? n : a + 12345;\n}\n")

    def test_what_a_call_passes_on_is_compared(self):
        rows = self.judged(self.REACHED)   # bug is inline assembly: only its caller has a model
        self.assertEqual({name: rows[name]["agree"] for name in ("beside", "release", "placed", "pass", "past")},
                         {"beside": 24, "release": 24, "placed": 24, "pass": 24, "past": 24})
        self.assertGreater(rows["can"]["agree"], 12)   # a null pointer on the way ends the other calls

    def test_a_planted_defect_in_what_a_call_passes_on_is_seen(self):
        for was, now, name in ((29477, 29478, "beside"), (8, 0, "release"), (2, 3, "placed"), (720, 712, "can"), (12345, 12346, "past")):
            rows = self.judged(self.REACHED, change=lambda t: t.replace(f"({was} : UInt64)", f"({now} : UInt64)") if f"k_{name}_u0" in t else t)
            self.assertGreater(rows[name]["differ"], 0, name)

    def test_a_unit_that_names_what_the_c_library_holds_does_not_change_the_harness(self):
        # the unit's malloc, stderr and the rest are stood in for; the harness's own printf still needs the library's
        file = "struct file;\nextern struct file *stderr, *stdout, *stdin;\n"
        uses = {"stderr": "put(stderr);", "stdout": "put(stdout);", "malloc": "malloc(n);", "free": "free(0);", "exit": "if (n == 5) exit(n);",
                "strcmp": "strcmp(0, 0);", "strlen": "strlen(0);", "fopen": "fopen(0, 0);", "fread": "fread(0, 1, 1, 0);",
                "fclose": "fclose(0);", "rewind": "rewind(0);", "vfprintf": "vfprintf(0, 0);", "strerror": "strerror(n);", "errno": "__errno_location();"}
        declared = ("int put(struct file *f);\nvoid *malloc(unsigned long n);\nvoid free(void *p);\nvoid __attribute__((noreturn)) exit(int n);\n"
                    "int strcmp(const char *a, const char *b);\nunsigned long strlen(const char *s);\nstruct file *fopen(const char *n, const char *m);\n"
                    "unsigned long fread(void *p, unsigned long s, unsigned long n, struct file *f);\nint fclose(struct file *f);\n"
                    "void rewind(struct file *f);\nint vfprintf(struct file *f, const char *s);\nchar *strerror(int n);\nint *__errno_location(void);\n")
        for name, use in uses.items():
            with self.subTest(name=name):
                rows = self.judged(file + declared + "int tool(int n)\n{\n\t" + use + "\n\treturn n ^ 1;\n}\nint next(int n)\n{\n\treturn n ^ 1;\n}\n",
                                   flags=["-std=gnu11", "-fno-builtin"])
                self.assertEqual((name, rows["next"]["agree"]), (name, 24))

    def test_some_calls_find_mostly_zero_memory(self):
        rows = self.counted("int at(unsigned int *n, long *where)\n{\n\treturn *n ? *(int *)*where : 7;\n}\n"
                            "long *list;\nint any(void)\n{\n\treturn list ? (int)*list : 8;\n}\n")
        self.assertGreater(rows["at"]["agree"], 0)    # a count of nothing; any other leads where no memory is
        self.assertEqual((agree.fill(3, 64).count(0) > 32, agree.fill(4, 64).count(0) < 8), (True, True))

    # memory of the shape the types say: an argument as large as its struct, and behind a pointer in it an object of its type
    SHAPED = ("struct ring { struct ring *next, *prev; };\nstruct part { int a; int b[3]; struct part *more; };\n"
              "struct whole { int n; char pad[280]; int far; struct part *part; const char *name; struct ring ring; };\n"
              "int far_field(struct whole *w)\n{\n\treturn w->far;\n}\n"
              "int through(struct whole *w)\n{\n\treturn w->part ? w->part->b[1] : 77;\n}\n"
              "int twice(struct whole *w)\n{\n\treturn w->part && w->part->more ? w->part->more->a : 78;\n}\n"
              "void store(struct whole *w, int n)\n{\n\tif (w->part)\n\t\tw->part->b[2] = n ^ 79;\n}\n"
              "int unguarded(struct whole *w)\n{\n\treturn w->part->a;\n}\n"
              "int length(struct whole *w)\n{\n\tint n = 0;\n\n\tif (!w->name)\n\t\treturn 80;\n\twhile (w->name[n])\n\t\tn++;\n\treturn n;\n}\n"
              "int empty(struct whole *w)\n{\n\treturn w->ring.next == &w->ring;\n}\n")

    def test_the_sample_memory_has_the_shape_its_types_say(self):
        seen = []
        rows = self.judged(self.SHAPED, seen=seen)
        self.assertEqual({name: (row["agree"], row["differ"]) for name, row in rows.items()},
                         {"far_field": (24, 0), "through": (24, 0), "twice": (24, 0), "store": (24, 0), "unguarded": (21, 0), "length": (24, 0), "empty": (24, 0)})
        answers = {name: {c["result"] for c in seen if c["function"] == name} for name in rows}
        self.assertIn(77, answers["through"])             # a pointer is null in some calls,
        self.assertGreater(len(answers["through"]), 10)   # and in most it leads to bytes of its own
        self.assertEqual(answers["empty"], {1})           # a ring starts as one of no members

    def test_a_planted_defect_behind_a_pointer_is_seen(self):
        for was, now, name in ((284, 280, "far_field"), (77, 76, "through"), (79, 78, "store"), (80, 81, "length")):
            rows = self.judged(self.SHAPED, change=lambda t: t.replace(f"({was} : UInt64)", f"({now} : UInt64)").replace(f"({was} : UInt32)", f"({now} : UInt32)") if f"k_{name}_u0" in t else t)
            self.assertGreater(rows[name]["differ"], 0, name)

    def test_a_callee_that_takes_a_va_list_is_recorded_by_its_type(self):
        rows = self.counted("typedef __builtin_va_list va_list;\nint vshow(int to, va_list args);\n"
                            "int pass(int to, va_list args)\n{\n\treturn vshow(to, args);\n}\nint next(int n)\n{\n\treturn n ^ 1;\n}\n")
        self.assertEqual(rows["next"]["agree"], 24)

    def test_a_callee_the_compiler_may_move_is_called_before_its_record(self):
        # gcd is declared const, so its call may be moved to where its value is used: after the record had begun
        rows = self.counted("unsigned int __attribute__((const)) gcd(unsigned int a, unsigned int b);\n"
                            "unsigned int lcm(unsigned int a, unsigned int b)\n{\n\tif (a && b)\n\t\treturn (a / gcd(a, b)) * b;\n\treturn 0;\n}\n")
        self.assertGreater(rows["lcm"]["agree"], 0)      # a zero argument: no call

    def test_a_symbol_the_file_defines_in_assembly_is_not_defined_again(self):
        self.counted('__asm__(".globl tramp\\ntramp: lea 1(%rdi), %eax\\n ret");\nint tramp(int n);\n'
                     "int use(int n)\n{\n\treturn tramp(n);\n}\nint next(int n)\n{\n\treturn n ^ 1;\n}\n")

    def test_a_crash_after_much_was_recorded_loses_only_that_call(self):
        # the records fill the output buffer, so part of one is already written when the call crashes
        rows = self.counted("static __attribute__((noinline)) unsigned int mix(unsigned int a)\n{\n\treturn a * 3;\n}\n"
                            "unsigned int many(unsigned int *p, unsigned long at)\n{\n\tunsigned int i, sum = 0;\n\n"
                            "\tfor (i = 0; i < 300; i++)\n\t\tsum += mix(i);\n\tp[at << 20] = sum;\n\treturn sum;\n}\n"
                            "unsigned int next(unsigned int n)\n{\n\treturn n ^ 1;\n}\n")
        self.assertGreater(rows["many"]["no_claim"], 0)
        self.assertEqual(rows["next"]["agree"], 24)

    def test_a_file_that_hides_its_symbols_still_links_the_harness(self):
        rows = self.counted("#pragma GCC visibility push(hidden)\nint next(int n)\n{\n\treturn n ^ 1;\n}\n")
        self.assertEqual(rows["next"]["agree"], 24)

    def test_a_pointer_to_an_empty_struct_is_sampled(self):
        rows = self.counted("struct none { };\nint next(struct none *p, int n)\n{\n\treturn n ^ 1;\n}\n")
        self.assertEqual(rows["next"]["agree"], 24)

    def test_a_pointer_to_a_type_the_lift_does_not_read_is_sampled(self):
        rows = self.counted("int wide(__int128 *p, int n)\n{\n\treturn n ^ 1;\n}\nint real(double *p, int n)\n{\n\treturn n ^ 2;\n}\n"
                            "int call(int (**p)(int), int n)\n{\n\treturn n ^ 3;\n}\nenum later;\nint named(enum later *p, int n)\n{\n\treturn n ^ 4;\n}\n")
        self.assertEqual({name: row["agree"] for name, row in rows.items()}, {"wide": 24, "real": 24, "call": 24, "named": 24})

    def test_an_endless_loop_of_recorded_calls_does_not_fill_the_memory(self):
        # each round calls step, and each call prints a record: what is printed must have an end too
        from unittest import mock
        printed = []

        def shell(*a, **kw):
            r = run(*a, **kw)
            printed.append(len(r.stdout))
            return r
        run = lift.shell
        with mock.patch.object(lift, "shell", shell):
            rows = self.counted("static __attribute__((noinline)) unsigned int step(unsigned int a)\n{\n\treturn a + 2;\n}\n"
                                "unsigned int until(unsigned int n)\n{\n\tunsigned int i = 0;\n\n\twhile (i != (n & 7))\n\t\ti = step(i);\n\treturn i;\n}\n"
                                "unsigned int next(unsigned int n)\n{\n\treturn n ^ 1;\n}\n")
        self.assertGreater(rows["until"]["agree"], 0)
        self.assertGreater(rows["until"]["no_claim"], 0)
        self.assertEqual(rows["next"]["agree"], 24)
        self.assertLess(max(printed), 4_000_000)

    def test_an_original_that_never_returns_is_no_claim(self):
        # i != n steps by 2: for an odd n it goes round for ever, and the calls after it must still be made
        rows = self.judged("unsigned int until(unsigned int *p, unsigned int n)\n{\n\tunsigned int i = 0;\n\n\twhile (i != (n & 7)) {\n\t\t*(volatile unsigned int *)p = i;\n\t\ti += 2;\n\t}\n\treturn i;\n}\n\n"
                           "unsigned int after(unsigned int n)\n{\n\treturn n + 1;\n}\n")
        self.assertEqual(rows["until"]["differ"], 0)
        self.assertGreater(rows["until"]["agree"], 0)      # an even n returns
        self.assertGreater(rows["until"]["no_claim"], 0)   # an odd n is stopped
        self.assertEqual((rows["after"]["agree"], rows["after"]["differ"]), (24, 0))

    def test_an_original_that_crashed_is_no_claim(self):
        rows = self.judged("void through(unsigned long *b, char c)\n{\n\t*(char *)*b = c;\n}\n")   # *b is seeded bytes: an address nothing holds
        self.assertEqual((rows["through"]["agree"], rows["through"]["differ"]), (0, 0))
        self.assertGreater(rows["through"]["no_claim"], 0)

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

    def test_an_assignment_reads_its_place_after_the_call_on_its_right(self):
        # C11 6.5.16.2p3: to a call, a compound assignment is one evaluation, so x |= f(&x) reads x after f has returned.
        # For x[*i] = f(i) C leaves the order open; the compiled original works the right side out first.
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:   # written here, not in a folder every function of which is counted
            (pathlib.Path(tmp) / "order.c").write_text(
                "__attribute__((noinline)) unsigned int bump(unsigned int *p)\n{\n\t*p += 1;\n\treturn 16;\n}\n\n"
                "void or_after(unsigned int *x)\n{\n\t*x |= bump(x);\n}\n\n"
                "unsigned int or_value(unsigned int *x)\n{\n\treturn *x ^= bump(x);\n}\n\n"
                "void place_after(unsigned int *x, unsigned int *i)\n{\n\t*i &= 3;\n\tx[*i] = bump(i);\n}\n\n"
                "unsigned int place_value(unsigned int *x, unsigned int *i)\n{\n\t*i &= 3;\n\treturn x[*i] = bump(i);\n}\n", encoding="utf-8")
            rows = {r["name"]: r for r in agree.check("order.c", tmp)}
        for name in ("or_after", "or_value", "place_after", "place_value"):
            with self.subTest(name):
                self.assertEqual((rows[name]["verdict"], rows[name]["differ"]), ("emitted", 0))
                self.assertGreater(rows[name]["agree"], 0)

    def test_planted_defects_in_frames_are_seen(self):
        import re

        def unfilled(text):   # the zero fill of {0} left out: the model would read missing bytes, never a wrong one
            return re.sub(r"\(kFill memory \(\d+ : UInt64\) \(0 : UInt8\) 32\)", "(ctor Option.some [(Map UInt64 UInt8)] memory)", text) if "k_zeroed_u0" in text else text

        def member(text):     # member b of a local struct read at member a's offset
            return re.sub(r"\(kAdd (\(\d+ : UInt64\)) \(4 : UInt64\)\)", r"\1", text) if "k_pair_first_u0" in text else text
        rows = {r["name"]: r for r in agree.check("tests/c/frame.c", str(ROOT), change=unfilled)}
        # the defect is never a wrong answer: a call that reads a member the fill alone set is no claim; one that reads
        # only a[0], written by its element, and a[3], written by the call, still agrees
        self.assertEqual(rows["zeroed"]["differ"], 0)
        self.assertGreater(rows["zeroed"]["no_claim"], 0)
        rows = {r["name"]: r for r in agree.check("tests/c/frame.c", str(ROOT), change=member)}
        self.assertGreater(rows["pair_first"]["differ"], 0)

    def test_a_bool_parameter_is_sampled_only_as_a_bool(self):
        # the original's _Bool holds 0 or 1 whatever the caller passed; a sample of 2 would be a value no call can give
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:   # written here, not in a folder every function of which is lifted
            (pathlib.Path(tmp) / "booleans.c").write_text(
                "int as_count(_Bool b, int x)\n{\n\treturn b + x;\n}\n\n"
                "int pick(_Bool on, int a, int b)\n{\n\treturn on ? a : b;\n}\n", encoding="utf-8")
            rows = {r["name"]: r for r in agree.check("booleans.c", tmp)}
        self.assertEqual((rows["as_count"]["verdict"], rows["as_count"]["differ"]), ("emitted", 0))
        self.assertGreater(rows["as_count"]["agree"], 0)
        self.assertEqual(rows["pick"]["differ"], 0)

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
                                               "counted", "none_given", "five", "use_five", "main",
                                               "second", "call_again", "box", "slot_value", "peek_total", "add_total", "after_peek", "depth",
                                               "through_helper", "chilly", "tally", "via_fn", "wrap_2", "noted", "after_add")})   # these last by a stand-in's answers
        self.assertEqual(judged["drop_pair"], (0, 0))
        by = {r["name"]: r for r in rows}
        self.assertEqual((by["depth"]["agree"], by["depth"]["stood"]), (24, 6))   # where its stack runs out, a stand-in answers its call to itself
        self.assertEqual((by["down"]["verdict"], by["from_asm"]["verdict"]), ("refused", "refused"))
        self.assertEqual((by["call_again"]["stood"], by["box"]["stood"]), (0, 0))   # an alias, and a callee with a build-time check: each ran
        self.assertGreater(by["boxed"]["agree"], 0)   # a function that holds a build-time check itself; where the check would fail, no claim
        self.assertEqual((by["boxed"]["differ"], by["boxed"]["cause"]), (0, None))
        self.assertEqual((by["after_add"]["stood"], by["after_peek"]["stood"]), (23, 0))   # only a callee that changes a named global is stood in for: one sample adds 0
        for name in ("through_helper", "chilly", "tally", "via_fn", "wrap_2", "noted"):   # each calls a function with no body here: a stand-in answers
            self.assertEqual((by[name]["differ"], by[name]["stubbed"]), (0, 0), name)
            self.assertGreater(by[name]["stood"], 0, name)
        causes = {r["name"]: r["cause"] for r in rows}
        self.assertIn("struct", causes["drop_pair"])    # a callee returning a struct: its calls cannot be printed yet
        self.assertIsNone(causes["wrap_2"])             # the call is written by the macro that writes the function

    def test_a_unit_compared_in_parts_is_compared_whole(self):
        import tempfile
        whole = [r["name"] for r in self.unit("unit")]
        with tempfile.TemporaryDirectory() as tmp:
            parts = [self.unit("unit", part=(k, 3), calls=tmp) for k in range(3)]
            files = {p.stem for p in pathlib.Path(tmp).iterdir()}
        self.assertEqual([r["name"] for rows in parts for r in rows], [n for k in range(3) for n in whole[k::3]])   # each once
        rows = {r["name"]: r for part in parts for r in part}
        self.assertEqual(files, {n for n, r in rows.items() if r["agree"] + r["differ"] + r["no_claim"]})
        self.assertEqual({r["differ"] for r in rows.values()}, {0})
        for name in ("bump", "scale", "second", "through_helper"):   # scale calls bump, which another part compares
            self.assertEqual((name, rows[name]["agree"]), (name, 24))

    def test_a_planted_defect_is_seen_in_the_part_that_holds_it(self):
        names = [r["name"] for r in self.unit("unit")]
        seen = [{r["name"]: r["differ"] for r in self.unit("unit", part=(k, 3), change=lambda t: t.replace("(7 : UInt64)", "(8 : UInt64)"))} for k in range(3)]
        self.assertGreater(seen[names.index("bump") % 3]["bump"], 0)
        self.assertEqual(sum("bump" in rows for rows in seen), 1)

    def test_a_part_that_is_none_is_refused(self):
        from uorc import __main__ as command
        import contextlib
        import io
        for part in ("3/3", "1", "a/2", "-1/2", "0/0"):
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual((part, command.main(["agree", "--part", part, "tests/c/memory.c"])), (part, 2))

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

    def test_a_callee_that_compiles_only_inside_its_caller_is_stood_in_for(self):
        rows = {r["name"]: r for r in self.unit("constasm")}
        self.assertEqual([(rows[n]["agree"], rows[n]["differ"], rows[n]["stood"]) for n in ("add_four", "twice_here")], [(24, 0, 24), (24, 0, 0)])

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
        self.assertEqual(rows["name_of"]["agree"], 24)   # an address the model made up: the text at it is compared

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


class Tables(unittest.TestCase):
    """A table given by a designated or short initializer list holds each named value, and zero elsewhere."""

    def test_the_named_members_hold_their_values(self):
        unit, nodes = modelled.load("clang", list(lift.DIALECT), "tests/c/tables.c", str(ROOT))
        texts = {n["name"]: modelled.emit(unit, n)[1] for n in nodes}
        self.assertIn("(8590131200 : UInt64)", texts["ftype"])   # by_type[2] = 3, [4] = 2: an enum's values, by designator
        self.assertIn("(21474836483 : UInt64)", texts["short_at"])   # 3, 5, and the rest zero
        self.assertIn("(9 : UInt64)", texts["local_designated"])

    @unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and evaluator")
    def test_they_answer_as_the_compiled_originals_do(self):
        rows = {r["name"]: r for r in agree.check("tests/c/tables.c", str(ROOT))}
        for name in ("ftype", "short_at", "local_designated"):
            self.assertEqual(rows[name]["differ"], 0, name)
            self.assertGreater(rows[name]["agree"], 0, name)

    @unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and evaluator")
    def test_a_table_read_as_zeros_is_seen(self):
        def zeros(text):   # short_at: the table's first word stored as zero, as when its elements were not read
            return text.replace("(21474836483 : UInt64)", "(0 : UInt64)") if "k_short_at" in text else text
        rows = {r["name"]: r for r in agree.check("tests/c/tables.c", str(ROOT), change=zeros)}
        self.assertGreater(rows["short_at"]["differ"], 0)


class Packed(unittest.TestCase):
    """A struct packed by an attribute after its closing brace is laid out packed: clang's layout is read after the unit."""

    def test_members_sit_where_the_packing_puts_them(self):
        unit, _ = modelled.load("clang", list(lift.DIALECT), "tests/c/packed.c", str(ROOT))
        self.assertEqual(unit.size(unit.type("struct screen")), 11)
        self.assertEqual((unit.field("struct params", "rsdp"), unit.field("struct params", "tail")), (12, 20))
        self.assertEqual(unit.size(unit.type("struct params")), 24)

    @unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and evaluator")
    def test_they_answer_as_the_compiled_originals_do(self):
        rows = {r["name"]: r for r in agree.check("tests/c/packed.c", str(ROOT))}
        for name in ("get_rsdp", "set_rsdp", "get_tail", "screen_end"):
            self.assertEqual(rows[name]["differ"], 0, name)
            self.assertGreater(rows[name]["agree"], 0, name)

    @unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and evaluator")
    def test_a_member_read_where_alignment_would_put_it_is_seen(self):
        def aligned(text):   # get_rsdp: the member read at 16, where an unpacked struct would hold it
            return text.replace("(12 : UInt64)", "(16 : UInt64)") if "k_get_rsdp" in text else text
        rows = {r["name"]: r for r in agree.check("tests/c/packed.c", str(ROOT), change=aligned)}
        self.assertGreater(rows["get_rsdp"]["differ"], 0)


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
        for name in ("memory", "calls", "frame", "loops", "exprs", "globals", "switch", "pointers", "gotos", "packed", "tables"):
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
