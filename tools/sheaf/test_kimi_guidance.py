"""Regression tests for reviewed hints on the project library backend."""
import hashlib
import re
import unittest

from kimi_guidance import guided, LIMIT


def request(**changes):
    data = dict(module="CombUnipotent.AC.SeedMatch", role="proof", provider="kimi",
                library_fragment=True, goal="immutable", prompt="Given α, prove the claim.",
                kimi_attempt=3, previous_attempt="prior")
    data.update(changes)
    return data


class GuidanceTests(unittest.TestCase):
    def setUp(self):
        self.filter = re.compile("unreviewed")

    def test_same_goal_and_budgets_new_prompt(self):
        req = request()
        got = guided(req, self.filter)
        self.assertEqual(req, request())
        for key in ("module", "goal", "kimi_attempt", "previous_attempt", "role"):
            self.assertEqual(got[key], req[key])
        self.assertTrue(got["prompt"].endswith(req["prompt"]))
        self.assertEqual(got["prompt_sha"], hashlib.sha256(got["prompt"].encode()).hexdigest())
        self.assertEqual(got, guided(req, self.filter))
        self.assertIn("carrier", got["guidance"])
        self.assertNotIn("operators", got["guidance"])
        with self.assertRaises(ValueError):
            guided(got, self.filter)

    def test_operator_scope_and_statement_separation(self):
        got = guided(request(module="CombUnipotent.CountingProof.HOneRLeft"), self.filter)
        self.assertIn("operators", got["guidance"])
        self.assertNotIn("carrier", got["guidance"])
        stmt = guided(request(role="statement"), self.filter)
        self.assertEqual(stmt["guidance"], ["binders", "scope"])
        self.assertNotIn("carrier", guided(request(module="CombUnipotent.Other"),
                                            self.filter)["guidance"])

    def test_unrelated_requests_are_untouched(self):
        for req in (request(provider="codex"), request(library_fragment=False),
                    request(design=True), request(role="definition")):
            self.assertIs(guided(req, self.filter), req)

    def test_bytes_and_room_for_retry(self):
        for size in (200, 4800, 6319, 6550, 7100, 7999, 8192):
            req = request(prompt="ℂ" * size)
            got = guided(req, self.filter)
            self.assertTrue(got["prompt"].endswith(req["prompt"]))
            self.assertLessEqual(len(got["prompt"].encode()), LIMIT)
            if got is not req:
                self.assertLessEqual(len(got["prompt"].encode()), LIMIT - 4608)
        self.assertNotIn("guidance", guided(request(prompt="ℂ" * 8192), self.filter))

    def test_reject_oversize_and_unreviewed_text(self):
        for text in ("ℂ" * 8193, "unreviewed"):
            with self.assertRaises(ValueError):
                guided(request(prompt=text), self.filter)
        with self.assertRaises(ValueError):
            guided(request(), re.compile("Lean guidance"))
