"""Tests for historical identity, source changes, pins and different specification owners."""
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest

import evidence
from module_graph import ROOT_MODULE, check, closure, users

A, B, S = ("CombUnipotent." + k for k in ("A", "B", "Spec"))
GRAPH = {ROOT_MODULE: [B, S], B: [A], A: [], S: []}
ROWS = [{"module": B, "statement_module": "-"}, {"module": S, "statement_module": "-"},
        {"module": B, "statement_module": S}]


class ReviewTest(unittest.TestCase):
    def test_imports(self):
        check(GRAPH, set(GRAPH))
        self.assertEqual(closure(GRAPH, [B]), {A, B})
        self.assertEqual(closure(users(GRAPH), [A]), {A, B, ROOT_MODULE})
        for bad in ({A: []}, {ROOT_MODULE: [A]}, {ROOT_MODULE: [], A: []},
                    {ROOT_MODULE: [A], A: [ROOT_MODULE]}):
            with self.assertRaises(ValueError):
                check(bad)
        with self.assertRaises(ValueError):
            check(GRAPH, set(GRAPH) - {S})

    def test_impact(self):
        changed = "changed source or import"
        same = "matching inputs"
        self.assertEqual(evidence.classify(GRAPH, [A], ROWS), [changed, same, changed])
        self.assertEqual(evidence.classify(GRAPH, [S], ROWS), [same, changed, changed])
        self.assertEqual(evidence.classify(GRAPH, [ROOT_MODULE], ROWS), [same] * 3)
        self.assertEqual(evidence.classify(GRAPH, None, ROWS), ["history unavailable"] * 3)
        for key in evidence.PINS:
            self.assertEqual(evidence.classify(GRAPH, [key], ROWS), ["changed build settings"] * 3)

    def test_history(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp).resolve()
            evidence.git(repo, ["init", "-q"])
            paths = evidence.paths(GRAPH)
            for key, rel in paths.items():
                (repo / rel).parent.mkdir(parents=True, exist_ok=True)
                (repo / rel).write_text(key + "\n")
            evidence.git(repo, ["add", "lean"])
            evidence.git(repo, ["-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
                                "-c", "commit.gpgsign=false", "commit", "-qm", "Fixture [skip ci]"])
            rev = evidence.git(repo, ["rev-parse", "HEAD"]).strip()
            ledger = [dict(r, declaration=str(i), revision=rev[:10], type_sha256="unchanged")
                      for i, r in enumerate(ROWS)]
            lib = SimpleNamespace(imports=GRAPH, status=lambda r: "same identity")

            def compare():
                return [r["comparison"] for r in evidence.review(lib, ledger, repo)]

            same = "matching inputs"
            changed = "changed source or import"
            self.assertEqual(compare(), [same] * 3)
            conflict = [*ledger, dict(ledger[0], type_sha256="different")]
            output = evidence.review(lib, conflict, repo)
            self.assertEqual([r["comparison"] for r in output],
                             ["conflicting type hashes", same, same, "conflicting type hashes"])
            (repo / paths[A]).write_text("Local revision\n")
            self.assertEqual(compare(), [changed, same, changed])
            (repo / paths[S]).write_text("Changed spec\n")
            self.assertEqual(compare(), [changed] * 3)
            (repo / paths["lean-toolchain"]).write_text("Another version\n")
            self.assertEqual(compare(), ["changed build settings"] * 3)
            # Even with changed modules, a toolchain mismatch is decisive.
            local = evidence.worktree(repo, GRAPH)
            self.assertEqual(evidence.differences(repo, rev, GRAPH, local),
                             (rev, ["lean-toolchain"]))
            self.assertEqual(evidence.differences(repo, "0" * 40, set(), {}), (None, None))
