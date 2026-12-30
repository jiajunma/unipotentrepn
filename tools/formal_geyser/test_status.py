"""Offline accounting snapshots for independent Formal Geyser runs."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import fgkey
from geyserkey import queue, status


class QueueTests(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.metrics = self.root / "metrics"
        self.metrics.mkdir()
        self.enterContext(patch.object(fgkey, "STATE", self.root))
        self.sacct = self.enterContext(patch.object(status.subprocess, "check_output"))
        self.sacct.return_value = ""

    def run_dir(self, digit):
        run = self.root / (digit * 24)
        run.mkdir(mode=0o700)
        queue.save(run / "request.json", dict(issue=7, mode="paper", cpus=4))
        return run

    def stage(self, run, phase, job, state="COMPLETED", **details):
        order = dict(request=queue.digest(queue.read(run / "request.json")))
        if phase == "verify":
            order["generation"] = queue.digest(queue.read(run / "generate.json"))
        record = dict(phase=phase, seal=queue.digest(order), run=run.name, job=job,
                      node="cu002", **details)
        queue.save(run / (phase + ".order"), order)
        queue.save(run / (phase + ".job"), {"job": job})
        queue.save(run / (phase + ".json"), record)
        (run / (job + ".log")).write_text(f"fgkey {run.name} {phase} {job} {queue.digest(record)}\n")
        self.sacct.return_value += f"{job}|{state}|0:0|cu002|10|cpu|yushilingroup|4|fgk-{phase}-{run.name}\n"

    def view(self, *names):
        return status.queue(self.root, self.metrics, names, fgkey.get, fgkey.check_receipt)

    def test_group_independent_runs_in_one_query(self):
        ready, empty, finished, active, failed, lost = map(self.run_dir, "abcdef")
        self.stage(ready, "generate", "11", rows=[dict(source="s")])
        self.stage(ready, "prepare", "12", "RUNNING")
        queue.save(ready / "prepare.ready", {"ready": 50, "idle_limit_s": 120})
        self.stage(empty, "generate", "13", rows=[dict(status="needs_gpt")])
        self.stage(finished, "generate", "14", rows=[dict(source="s")])
        self.stage(finished, "verify", "15")
        self.stage(active, "generate", "16", "PENDING")
        self.stage(failed, "generate", "17", "FAILED")
        self.stage(lost, "generate", "18", rows=[dict(source="s")])
        (lost / "18.log").unlink()
        with patch.object(status.time, "time", return_value=117.5):
            groups = self.view()
        self.assertEqual([r["run"] for r in groups["review"]], [ready.name])
        self.assertIs(groups["review"][0]["prepare"]["ready"], True)
        self.assertEqual(groups["review"][0]["idle_remaining_s"], 53)
        self.assertCountEqual([r["run"] for r in groups["result"]], [empty.name, finished.name])
        self.assertEqual([r["run"] for r in groups["waiting"]], [active.name])
        self.assertCountEqual([r["run"] for r in groups["inspect"]], [failed.name, lost.name])
        self.sacct.assert_called_once()
        self.assertEqual(self.sacct.call_args.args[0][3], "11,12,13,14,15,16,17,18")
        self.assertFalse((finished / "record.json").exists())
        self.assertFalse((ready / "verify.order").exists())
        self.assertEqual(list(self.metrics.iterdir()), [])

    def test_single_status_deduplicates_shared_job(self):
        run = self.run_dir("a")
        self.stage(run, "generate", "12")
        self.stage(run, "prepare", "13", "RUNNING")
        queue.save(run / "verify.job", {"job": "13"})
        result = status.status(run)
        self.sacct.assert_called_once()
        self.assertEqual(self.sacct.call_args.args[0][3], "12,13")
        self.assertEqual(result["verify"]["job"], result["prepare"]["job"])
        self.assertNotIn("ready", result["verify"])
        self.assertEqual(result["attempts"], 0)

    def test_shortest_idle_window_first(self):
        a, b, c = map(self.run_dir, "abc")
        for i, run in enumerate((a, b, c)):
            self.stage(run, "generate", str(i + 1), rows=[dict(source="s")])
            if i:
                self.stage(run, "prepare", str(i + 5), "RUNNING")
                queue.save(run / "prepare.ready", {"ready": 100, "idle_limit_s": 120 // i})
        with patch.object(status.time, "time", return_value=180):
            items = self.view()["review"]
        self.assertEqual([r["run"] for r in items], [c.name, b.name, a.name])
        self.assertEqual([r.get("idle_remaining_s") for r in items], [0, 40, None])

    def test_selection_skips_recorded_and_malformed_siblings(self):
        archived, damaged, unknown = map(self.run_dir, "abc")
        data = {"run": archived.name}
        queue.save(archived / "record.json", data)
        queue.save(self.metrics / (archived.name + ".json"), data)
        (damaged / "request.json").write_text("invalid")
        queue.save(unknown / "generate.order", {})
        self.assertEqual(self.view(archived.name)["recorded"][0]["run"], archived.name)
        self.assertEqual([r["run"] for r in self.view()["inspect"]], [damaged.name, unknown.name])
        for names in [("bad",), (unknown.name, unknown.name)]:
            with self.assertRaisesRegex(ValueError, "distinct run IDs"):
                self.view(*names)
        self.sacct.assert_not_called()

    def test_unconfirmed_if_missing_duplicate_or_bad_fields(self):
        run = self.run_dir("d")
        self.stage(run, "generate", "7", rows=[])
        one = self.sacct.return_value
        for output in ["", one + one, "7|COMPLETED\n", one.replace("|10|", "|bad|")]:
            self.sacct.return_value = output
            self.assertEqual(status.state(run, "generate"), dict(job="7", state="unconfirmed"))
            self.assertEqual(self.view()["inspect"][0]["run"], run.name)
        self.sacct.return_value = one.replace("|0:0|", "|1:0|")
        self.assertEqual(self.view()["inspect"][0]["run"], run.name)

    def test_accounting_chunks_large_selections(self):
        status.accounting([str(i) for i in range(129)] * 2)
        self.assertEqual(self.sacct.call_count, 2)
        jobs = [n for call in self.sacct.call_args_list for n in call.args[0][3].split(",")]
        self.assertCountEqual(jobs, map(str, range(129)))
