"""Ensure that old evidence stays attached to its exact historical scope."""
from types import SimpleNamespace
import unittest

import library
from records import DATA, lines, read


class LibraryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib = library.Library(fresh=True)

    def test_evidence(self):
        stats, exceptions = library.reconcile(self.lib)
        baseline = read(DATA / "migration/baseline.json")
        self.assertGreaterEqual(sum(stats["replay_rows"].values()), baseline["replay_rows"]["count"])
        self.assertGreaterEqual(sum(stats["authors"].values()), baseline["contributions"]["count"])
        self.assertEqual(stats["replay_identities"]["same identity"] + len(exceptions),
                         sum(stats["replay_identities"].values()))
        self.assertGreater(stats["specification_rows"], 0)
        self.assertGreater(stats["projection_rows"], 0)
        self.assertGreater(stats["identities_with_multiple_type_hashes"], 0)

    def test_historical_names(self):
        for record in lines(DATA / "migration/imported.jsonl"):
            if record.get("lean"):
                self.assertEqual(self.lib.status(record["lean"]), "same identity")
        self.assertIn("YoungDiagram", self.lib.reader)
        for name in self.lib.external:
            self.assertEqual(self.lib.status(dict(declaration=name)), "Mathlib owner")
        for name in self.lib.shared - self.lib.external.keys():
            self.assertEqual(self.lib.status(dict(module=self.lib.current[name].module,
                                                  declaration=name)), "multiple owners")

    def test_reader_history(self):
        changes = library.reader_changes(self.lib)
        self.assertEqual(len(changes), 224)
        self.assertEqual(sum(len(r["labels"]) for r in changes.values()), 227)
        visit = changes["BMSZ.AC.HC.vogan_comparison"]
        self.assertIn("BMSZ.AC.HC.comparison_of_witness", visit["current"])
        self.assertEqual(visit["labels"], ["thm:ac_vogan"])
        self.assertEqual(self.lib.status(visit), "retired")
        self.assertEqual(sum(r["action"] == "namespace" for r in changes.values()), 57)

    def test_scope_guard(self):
        decl = library.Decl("A.foo", "CombUnipotent.X", "theorem", False, 3, (), (),
                            "CombUnipotent.X")
        lib = SimpleNamespace(current={decl.name: decl}, shared=set())
        old = dict(declaration=decl.name, module=decl.module)
        cases = [({}, "same identity"), ({"declaration": "A.gone"}, "retired"),
                 ({"module": "CombUnipotent.Y"}, "moved"),
                 ({"requested": "instance"}, "changed instance"),
                 ({"kind": "definition"}, "changed kind"),
                 ({"projection_of": "A"}, "retired projection source"),
                 ({"statement": "old", "statement_module": "X"}, "changed specification owner")]
        for patch, status in cases:
            self.assertEqual(library.Library.status(lib, dict(old, **patch)), status)

    def test_reference_kinds(self):
        node = self.lib.current["BMSZ.Theory.LeviExtension.CompactBase.covariant_fibre_equiv"]
        self.assertEqual(node.kind, "theorem")
        self.assertIn("BMSZ.Theory.LeviExtension.CompactBase.covariant_injective", node.value)
        self.assertNotIn("BMSZ.Theory.LeviExtension.CompactBase.covariant_injective", node.type)
        self.assertIn("#L", node.link())
