"""uorc project: the C under a folder as one LexLean project, and --check saying whether it is current."""
import io
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from uorc import agree, project  # noqa: E402


@unittest.skipUnless(agree.tools(), "UORC_MODELLED does not name the other lane's prelude and project")
class Project(unittest.TestCase):
    def run_project(self, *argv):
        out = io.StringIO()
        return project.main(list(argv), out.write), out.getvalue()

    def test_a_projection_is_current_until_its_source_changes(self):
        with tempfile.TemporaryDirectory() as tmp:
            src, dest = pathlib.Path(tmp) / "src", pathlib.Path(tmp) / "out"
            shutil.copytree(ROOT / "tests/c", src, ignore=shutil.ignore_patterns("shapes.*"))
            code, said = self.run_project(str(src), "--out", str(dest))
            self.assertEqual(code, 0, said)
            frontier = (dest / "frontier.toml").read_text(encoding="utf-8")
            self.assertIn("lifted = 88", frontier)
            self.assertIn('[[refused]]\nfunction = "last_positive"\nsource = "loops_refused.c"\ncause = "read of a local before it is set"', frontier)
            self.assertIn('definition = "k_sum_to_u', frontier)
            self.assertIn("is the current projection", self.run_project(str(src), "--out", str(dest), "--check")[1])
            with open(src / "loops.c", "a", encoding="utf-8") as f:   # the planted change: one more function
                f.write("\nint one_more(int x)\n{\n\treturn x + 1;\n}\n")
            code, said = self.run_project(str(src), "--out", str(dest), "--check")
            self.assertEqual(code, 1)
            self.assertIn("is not the current projection", said)
            self.assertIn("src/Lifted.lex.tex", said)

    @unittest.skipUnless(os.environ.get("UORC_LEXLEAN"), "UORC_LEXLEAN is not set: lexlean check is not run here")
    def test_the_projection_passes_lexlean_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = pathlib.Path(tmp) / "out"
            self.assertEqual(self.run_project(str(ROOT / "tests/c"), "--out", str(dest))[0], 0)
            if sys.platform == "win32":
                path = subprocess.run(["wsl", "-e", "wslpath", "-a", str(dest).replace("\\", "/")], capture_output=True, text=True, check=True).stdout.strip()
                run = subprocess.run(["wsl", "-e", "bash", "-lc", f"cd '{path}' && lexlean lock && lexlean check"], capture_output=True, text=True)
            else:
                run = subprocess.run("lexlean lock && lexlean check", shell=True, cwd=dest, capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, (run.stdout + run.stderr)[:800])


if __name__ == "__main__":
    unittest.main()
