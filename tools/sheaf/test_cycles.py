import unittest

import cycles
from records import DATA, read


class CycleTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graph, cls.docs = cycles.load()
        cls.archived, cls.links = cycles.history(cls.graph)

    def test_baseline(self):
        baseline = read(DATA / "migration/baseline.json")
        self.assertGreaterEqual(len(self.graph), baseline["companion_and_comparison"]["count"])
        self.assertEqual(len(self.links["C-9.4"]), 120)
        self.assertFalse(set(self.links["C-9.4"]) & set(self.links["I1"]))
        self.assertEqual(set.union(*(set(s) for s in self.links.values())), set(self.archived))
        self.assertTrue(all(s["text"].strip() for s in self.docs.values()))

    def test_aggregation(self):
        for step in ("CFM3", "CFM4", "CFM5"):
            self.assertIn(step, self.links[step])
        self.assertIn("CovariantFibreEquiv", self.archived["CFM3"]["proof_deps"])
        self.assertIn("CovariantFibreEquiv", self.links["CFM3"])
        owner = self.archived["CovariantFibreEquiv"]["lean"]
        self.assertEqual(owner["declaration"],
                         "BMSZ.Theory.LeviExtension.CompactBase.covariant_fibre_equiv")
        self.assertIn("CFM4fibre", self.graph["CFM4"]["needs"])
        self.assertIn("CFM4", self.graph["CFM5"]["needs"])

    def test_written_and_formal_views_are_distinct(self):
        cited, other = cycles.readings(self.graph)
        self.assertIn("ACCFM1", cited["CFM1"])
        self.assertNotIn("ACCFM1", other)
        self.assertFalse(set(other) & set().union(*map(set, cited.values())))
        self.assertIn("CR4", self.graph["CS3"]["needs"])
        self.assertNotIn("CS3", self.archived)
        self.assertEqual(self.graph["AC05"]["status"], "conditional")

    def test_review(self):
        for step in (dict(text="Unknown", uses=[]),
                     dict(text="Unknown", uses=["Id"], elementary=True)):
            self.assertIn("step 1", cycles.gaps(dict(kind="statement", proof=[step])))
        self.assertIn("written proof", cycles.gaps(dict(kind="statement")))
        self.assertIn("published declaration", cycles.gaps(dict(kind="definition")))

    def test_alternate(self):
        self.assertEqual(self.graph["D5"]["route"], "alternate")
        self.assertEqual(self.graph["AC01"]["route"], "comparison")
        self.assertIn("AC01", self.graph["AC02"]["needs"])
        self.assertIn("D5e", self.graph["D5"]["needs"])
        self.assertNotEqual(self.graph["CFM3"]["needs"], self.archived["CFM3"]["proof_deps"])
