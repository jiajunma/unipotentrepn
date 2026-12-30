"""Local routing tests. Never contact a scheduler or a model."""
import unittest
from types import SimpleNamespace
from unittest.mock import Mock

import ac_wave as wave


class DispatchTests(unittest.TestCase):
    def setUp(self):
        self.rows = [
            dict(attempt=k * 24, event="planned", provider="kimi", node=k.upper(),
                 group="private") for k in "abcd"
        ]
        self.pairs = [r["attempt"] + ":" + "0" * 64 for r in self.rows]

    def test_history_uses_last_state_and_group(self):
        rows = self.rows + [dict(self.rows[1], event="submitted"),
                            dict(self.rows[2], event="landed", group="elsewhere")]
        state = wave.states(rows, "private")
        self.assertEqual(state["b" * 24]["event"], "submitted")
        self.assertEqual(state["c" * 24]["event"], "planned")
        self.assertEqual(wave.states(rows, "other"), {})

    def test_width_and_retry(self):
        state = wave.states(self.rows, "private")
        for slots in range(5):
            for kimi in range(5):
                width = min(slots, kimi)
                self.assertEqual(wave.select(self.pairs, state, dict(total=slots, kimi=kimi)),
                                 (self.pairs[:width], self.pairs[width:]))
        for event in ("submitted", "submitting", "candidate", "landed",
                      "service_failed", "compile_failed"):
            state["a" * 24]["event"] = event
            self.assertEqual(wave.select(self.pairs, state, dict(total=2, kimi=3)),
                             (self.pairs[1:3], self.pairs[3:]))

    def test_reject_invalid_selections(self):
        state = wave.states(self.rows, "private")
        for invalid in ([self.pairs[0]] * 2, ["bad"], [self.pairs[0][:-1]],
                        [self.pairs[0], self.pairs[0][:-1] + "1"],
                        ["f" * 24 + ":" + "1" * 64]):
            with self.assertRaises(ValueError):
                wave.select(invalid, state, dict(total=4, kimi=4))
        state["b" * 24]["node"] = "A"
        with self.assertRaises(ValueError):
            wave.select(self.pairs, state, dict(total=4, kimi=4))
        state["a" * 24]["provider"] = "codex"
        with self.assertRaises(ValueError):
            wave.select(self.pairs[:1], state, dict(total=4, kimi=4))

    def test_collect_only_library_attempts_in_flight(self):
        lib = Mock()
        lib.jobs.lookup.side_effect = [(None, dict(library_fragment=False)),
                                       (None, dict(library_fragment=True))]
        lib.collect.side_effect = lambda key: print('{"state":"candidate"}')
        state = wave.states(self.rows, "private")
        state["b" * 24]["event"] = "submitting"
        state["d" * 24]["event"] = "submitted"
        self.assertEqual(wave.collect(lib, state), [{"state": "candidate"}])
        lib.collect.assert_called_once_with("d" * 24)

    def test_header_delimiters(self):
        code = lambda s: [("code", 0, len(s))]
        wave.check_delimiters("theorem A {X : Type} [Ring X] (x : X) : x = x", code)
        for broken in ["(x : X))", "⟨x, y", "([)]", "⦃a : X}", "(h : f (g x))) : True"]:
            with self.assertRaises(ValueError):
                wave.check_delimiters(broken, code)
        wave.check_delimiters(")(", lambda s: [("comment", 0, 1), ("string", 1, 2)])

    def test_missing_import_keeps_the_entire_original_candidate(self):
        src = b"import A\n\ntheorem claim : True := by trivial\n"
        prefix = "import CombUnipotent.LeviExtension.Aux"
        digest = lambda data: data
        exact = (prefix + "\n").encode() + src
        self.assertEqual(wave.missing_import(src, exact, ["Aux"], digest), prefix)
        self.assertIsNone(wave.missing_import(src, exact, ["Other"], digest))
        self.assertIsNone(wave.missing_import(src, exact + b" ", ["Aux"], digest))
        self.assertIsNone(wave.missing_import(exact, exact, ["Aux"], digest))
        with self.assertRaises(ValueError):
            wave.missing_import(src, exact, ["Aux\nopen X"], digest)

    def test_local_bindings_keep_body_guard(self):
        good = ("theorem point :\n  let D' := f (R := R)\n"
                "  letI : Module P V :=\n    myModule\n  Nonempty D'")
        self.assertTrue(wave.declaration_only(good))
        self.assertTrue(wave.declaration_only("theorem t : let x := 0\n  x = x"))
        for rest in (" := by\n  exact a", " :=\n    b", "\n  where\n    f := x",
                     "\n  | x => x", " := by\n    let z := 1\n    exact e"):
            self.assertFalse(wave.declaration_only(good + rest))
        self.assertFalse(wave.declaration_only("theorem t : True := by trivial"))
        self.assertFalse(wave.declaration_only("theorem t :\n  letI : C M :="))

    def test_changed_driver_or_pin_requires_new_plan(self):
        for field in ("driver", "pin"):
            lib = SimpleNamespace(GROUP="private", validate=Mock(), jobs=Mock(),
                                  next_request=Mock(), req_for=Mock(return_value={}), plan=Mock())
            lib.jobs.driver.return_value = {"adapter": "a"}
            lib.jobs.lean.pin.return_value = "toolchain"
            req = dict(node="A", role="proof", driver={"adapter": "a"}, pin="toolchain")
            req[field] = "stale"
            lib.jobs.lookup.return_value = (None, req)
            lib.next_request.return_value = dict(node="A", role="proof")
            lib.plan.side_effect = lambda nodes: print('{"node":"A","request":"fresh"}')
            self.assertEqual(wave.prepare(lib, ["A"], self.rows),
                             [dict(node="A", request="fresh")])
            lib.validate.assert_not_called()
            lib.plan.assert_called_once_with(["A"])

    def test_one_collector_for_the_actual_jobs(self):
        state = wave.states(self.rows, "private")
        for row, job in zip(state.values(), [85, "85", 91, 99]):
            row.update(event="submitted", job=job)
        with unittest.mock.patch.object(wave.subprocess, "run") as run:
            run.return_value.stdout = "133;cluster\n"
            self.assertIsNone(wave.collect_after([], state))
            run.assert_not_called()
            self.assertEqual(wave.collect_after(self.pairs[:3], state), "133")
            self.assertEqual(run.call_args.args[0],
                             ["sbatch", "--parsable", "--dependency=afterany:85:91",
                              "tools/sheaf.sbatch", "project-cpu-exempt", "ac-wave"])
            state["a" * 24]["job"] = None
            with self.assertRaises(ValueError):
                wave.collect_after(self.pairs[:1], state)
            run.assert_called_once()

    def test_reuse_and_codex_review(self):
        lib = SimpleNamespace(GROUP="private", validate=Mock(), jobs=Mock(),
                              next_request=Mock(), req_for=Mock(return_value={}), plan=Mock())
        req = dict(node="A", role="proof", prompt_sha="0" * 64, kimi_attempt=2)
        req.update(driver={}, pin="fixed")
        lib.jobs.driver.return_value = {}
        lib.jobs.lean.pin.return_value = "fixed"
        lib.jobs.lookup.return_value = (None, req)
        lib.next_request.return_value = req
        lib.plan.side_effect = lambda nodes: print('{"node":"E","state":"codex_review"}')
        records = wave.prepare(lib, ["E", "A"], self.rows)
        self.assertEqual(records[0]["state"], "codex_review")
        self.assertTrue(records[1]["reused"])
        lib.plan.assert_called_once_with(["E"])
        lib.validate.assert_called_once_with(req, self.rows)
        with self.assertRaises(ValueError):
            wave.prepare(lib, ["A", "A"], self.rows)


if __name__ == "__main__":
    unittest.main()
