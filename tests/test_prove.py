"""uorc prove: agreeing calls stated as theorems, and the loop that has the verifier decide them.

The verifier needs Lean and more memory than a laptop may have free, so the loop is tested here against a stand-in
that answers as `lexlean verify` does (its LLV7005 wording and its source locations); the real verifier runs in CI.
"""
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from uorc import agree, prove  # noqa: E402


def project(theorems):
    """A folder holding a module with the given theorem names and the statements.json that names them."""
    folder = pathlib.Path(tempfile.mkdtemp())
    (folder / "src").mkdir()
    text = "head\n\ndefinition{\n  name: k_f_u0,\n  body: x,\n  axioms: [Quot.sound, propext]\n}\n"
    for t in theorems:
        text += "\ntheorem{\n  name: " + t + ",\n  parameters: [],\n  statement: (s),\n  proof: reflexivity{},\n  axioms: [Quot.sound, propext]\n}\n"
    (folder / "src/Lifted.lex.tex").write_text(text, encoding="utf-8")
    rows = [{"kind": "stated", "theorems": [{"name": t, "kappa": "k"} for t in theorems]}]
    (folder / "statements.json").write_text(json.dumps({"functions": rows}), encoding="utf-8")
    return folder


def line_of(folder, name):
    text = (folder / "src/Lifted.lex.tex").read_text(encoding="utf-8")
    return text[:text.index("name: " + name)].count("\n") + 1


class Decide(unittest.TestCase):
    def test_a_clean_run_proves_every_theorem_present(self):
        folder = project(["a", "b"])
        self.assertEqual(prove.decide(folder, lambda f: (0, "")), {"a": ("proved", None), "b": ("proved", None)})

    def test_an_observed_axiom_set_is_learned_and_the_run_repeated(self):
        folder = project(["a"])
        runs = []

        def run(f):
            runs.append((f / "src/Lifted.lex.tex").read_text(encoding="utf-8"))
            if "axioms: [propext]\n}\n" in runs[-1].split("name: a,")[1]:
                return 0, ""
            return 1, "error[LLV7005]: `UorcModelled.Lifted.a` violates its exact axiom policy: observed [propext]"
        self.assertEqual(prove.decide(folder, run), {"a": ("proved", None)})
        self.assertEqual(len(runs), 2)

    def test_a_theorem_a_diagnostic_points_into_is_refused_and_the_rest_decided(self):
        folder = project(["a", "b"])
        bad = line_of(folder, "b") + 2

        def run(f):
            text = (f / "src/Lifted.lex.tex").read_text(encoding="utf-8")
            if "name: b," in text:
                return 1, f"error[LLV6001]: the kernel did not reduce both sides alike\n  --> src/Lifted.lex.tex:{bad}:3"
            return 0, ""
        verdicts = prove.decide(folder, run)
        self.assertEqual(verdicts["a"], ("proved", None))
        self.assertEqual(verdicts["b"][0], "refused")
        self.assertIn("LLV6001", verdicts["b"][1])

    def test_a_failure_nothing_points_at_decides_nothing(self):
        folder = project(["a"])
        self.assertEqual(prove.decide(folder, lambda f: (137, "Killed"))["a"][0], "undecided")


@unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and evaluator")
class Stated(unittest.TestCase):
    def test_agreeing_calls_become_theorems_lexlean_check_reads(self):
        files = prove.projection("tests/c/memory.c", str(ROOT), per_function=1)
        rows = {f["function"]: f for f in json.loads(files["statements.json"])["functions"]}
        self.assertEqual(rows["bump"]["kind"], "stated")
        self.assertEqual(rows["bump"]["theorems"][0]["name"], "k_bump_u0_call_1")
        text = files["src/Lifted.lex.tex"].decode()
        self.assertIn("name: k_bump_u0_call_1,", text)
        self.assertIn("proof: reflexivity{}", text)
        if not os.environ.get("UORC_LEXLEAN"):
            return
        with tempfile.TemporaryDirectory(dir=ROOT / "tests", ignore_cleanup_errors=True) as tmp:   # WSL may still hold the folder
            prove.write(tmp, files)
            shell = ["wsl", "-e", "bash", "-lc"] if os.name == "nt" else ["bash", "-lc"]
            r = subprocess.run(shell + ["lexlean lock >/dev/null && lexlean check"], cwd=tmp, capture_output=True)
            self.assertEqual(r.returncode, 0, r.stderr.decode(errors="replace")[:500])

    def test_a_function_whose_calls_cross_a_boundary_is_not_stated(self):
        files = prove.projection("tests/c/calls.c", str(ROOT), per_function=1)
        rows = json.loads(files["statements.json"])["functions"]
        crossing = [f for f in rows if f["kind"] == "not stated"]
        self.assertTrue(crossing)
        self.assertTrue(all("boundary" in f["cause"] for f in crossing))


if __name__ == "__main__":
    unittest.main()
