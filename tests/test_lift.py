"""The committed lift is the generation of the fixtures, and every vector is the compiled original's answer (UC-09)."""
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from uorc import __main__ as cli  # noqa: E402


class Lift(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows, cls.theorems, cls.text, cls.frontier = cli.lifted_texts(ROOT / "fixtures")

    def test_model_is_the_generation_of_the_fixtures(self):
        self.assertEqual((ROOT / "app/src/Lifted.lex.tex").read_text(encoding="utf-8"), self.text)

    def test_register_is_the_generation_of_the_fixtures(self):
        self.assertEqual((ROOT / "frontier.toml").read_text(encoding="utf-8"), self.frontier)

    def test_every_function_has_one_row_and_refusals_name_a_cause(self):
        names = [r["function"] for r in self.rows]
        self.assertEqual(len(names), len(set(names)))
        for r in self.rows:
            self.assertIn(r["kind"], ("lifted", "residue", "foreign", "effect"))
            self.assertTrue(r.get("definition") or r.get("detail") or r.get("effect"))

    def test_the_register_names_every_vector_theorem(self):
        ids = (ROOT / "model/ids.toml").read_text(encoding="utf-8")
        for t in self.theorems:
            self.assertIn(f'"{t}"', ids)


if __name__ == "__main__":
    unittest.main()
