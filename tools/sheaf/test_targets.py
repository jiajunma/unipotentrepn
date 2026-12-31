import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from records import ROOT
import targets


class PaperTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = targets.register()

    def test_ids(self):
        self.assertEqual(len(self.data), 285)
        results = [k for k, d in self.data.items() if d["result"]]
        self.assertEqual([sum(k.startswith(p) for k in results) for p in "AC"], [111, 92])
        tasks = [d["task"]["issue"] for d in self.data.values() if d["task"]]
        self.assertEqual(len(set(tasks)), len(tasks))
        self.assertNotIn(40, tasks)
        for k, d in self.data.items():
            if k in results:
                self.assertEqual(d["task"] is None, d["state"] in ("P", "E"))
            self.assertTrue((ROOT / d["route"].split("#")[0]).is_file())

    def test_scopes(self):
        self.assertEqual(len(targets.corrections()), 19)
        self.assertIn("C01", self.data["A-3.6"]["corrections"])
        self.assertIn("A06", self.data["A-9.5"]["corrections"])
        self.assertEqual(self.data["A-9.5"]["task"]["issue"], 689)
        self.assertEqual(self.data["C-4.22"]["kind"], "Hypothesis")
        self.assertIsNotNone(self.data["C-4.22"]["task"])
        self.assertFalse(self.data["C-4.14"]["result"])
        self.assertIn("v4", self.data["C-2.1"]["source"])

    def test_live(self):
        with TemporaryDirectory() as directory:
            tsv = Path(directory) / "issues.tsv"
            tsv.write_text("issue\tstate\tpriority\n689\tclosed\tP0\n")
            with self.assertRaisesRegex(ValueError, "689"):
                targets.check_live({"A-9.5": self.data["A-9.5"]}, tsv)
