"""Regression tests for dependency selection using the published issue snapshot."""

import json
import unittest

from preview import PROJECT, SNAPSHOT, load_issues


class DependencyScopeTests(unittest.TestCase):
    def setUp(self):
        self.issues = json.loads((SNAPSHOT / "issues.json").read_bytes())

    def issue(self, n):
        return next(i for i in self.issues if i["issue_number"] == n)

    def load(self, *numbers):
        return load_issues(PROJECT, json.dumps(self.issues).encode(), numbers)

    def test_transitive_dependencies_and_closed_references(self):
        plan = self.load(15)
        self.assertEqual(set(plan), {9, 11, 12, 13, 14, 15})
        self.assertEqual(plan[14]["closed_references"], [5])
        self.assertEqual(plan[14]["unmet"], [12, 13])
        self.assertEqual(plan[12]["unmet"], [11])

    def test_union(self):
        self.assertEqual(set(self.load(3, 13, 3)), {2, 3, 11, 12, 13})

    def test_stale_unrelated_checklist(self):
        self.issue(3)["body"] = self.issue(3)["body"].replace("#2.", "#1.")
        self.assertEqual(set(self.load(9)), {9})
        for roots in [(), (3,), (16,)]:
            with self.assertRaisesRegex(ValueError, "Prerequisite mismatch #3"):
                self.load(*roots)

    def test_closed_reference_needs_completion(self):
        self.issue(5)["state_reason"] = "not_planned"
        with self.assertRaisesRegex(ValueError, "Manual review needed for closed issue #5"):
            self.load(15)

    def test_unknown_or_closed_focus(self):
        with self.assertRaisesRegex(ValueError, "Unindexed focus issue #99"):
            self.load(99)
        with self.assertRaisesRegex(ValueError, "Focus issue #1 is closed"):
            self.load(1)

    def test_snapshot_must_still_match_index(self):
        self.issues.remove(self.issue(7))
        with self.assertRaisesRegex(ValueError, "Duplicate or unindexed issue"):
            self.load(9)
