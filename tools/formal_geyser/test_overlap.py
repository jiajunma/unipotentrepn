"""Offline tests for concurrent import builds. No live submissions or API calls."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

import fgkey
from geyserkey import clients, overlap, queue, report, verify, worker
from test_fgkey import packet


class OverlapTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.run = self.root / ("d" * 24)
        self.run.mkdir()
        self.batch = packet(1, 2)
        self.batch.update(mode="paper", issue=7, revision="a" * 40)
        for task in self.batch["tasks"]:
            task.update(item="A-6.1")
        self.request = dict(mode="paper", issue=7, project=str(self.root),
                            revision=self.batch["revision"], issues=None,
                            cpus=16, build_cpus=8, timeout=60, minutes=10,
                            concurrency=2, site_concurrency=1, overlap_build=True,
                            batch=queue.digest(self.batch))
        self.prepare = dict(run=self.run.name, phase="prepare", submitted=5,
                            request=queue.digest(self.request), cpus=8, sources={})
        self.job = dict(job="51", state="RUNNING", name="fgk-prepare-" + self.run.name,
                        exit="0:0", partition="cpu", account="yushilingroup", node="cu002", cpus=8)
        self.approval = dict(review="b" * 64, generation="c" * 64, exclude=["t2"])
        for name, obj in [("request.json", self.request), ("batch.json", self.batch),
                          ("prepare.order", self.prepare), ("prepare.job", {"job": "51"})]:
            queue.save(self.run / name, obj)
        self.enterContext(patch.object(fgkey, "PYTHON", Path(__file__)))
        self.state = self.enterContext(patch.object(fgkey, "state", return_value=self.job))
        self.sbatch = self.enterContext(patch.object(fgkey.subprocess, "run",
                                                   return_value=SimpleNamespace(returncode=0, stdout="72")))

    def approve(self):
        return fgkey.submit(self.run, "verify", **self.approval)

    def wait(self):
        return overlap.wait_for_review(self.run, self.prepare, "51", remaining=0)

    def complete(self, phase, **fields):
        self.job["state"] = "COMPLETED"
        order = queue.read(self.run / (phase + ".order"))
        receipt = dict(job="51", node="cu002", phase=phase, run=self.run.name,
                       seal=queue.digest(order), **fields)
        queue.save(self.run / (phase + ".json"), receipt)
        (self.run / "51.log").write_text(f"fgkey {self.run.name} {phase} 51 {queue.digest(receipt)}\n")

    def test_single_handoff_to_same_allocation(self):
        result = self.approve()
        self.assertEqual(result["job"], "51")
        self.assertTrue(result["reused"])
        order = self.wait()
        self.assertEqual(order["exclude"], ["t2"])
        self.assertEqual(order["prepare"], queue.digest(self.prepare))
        self.assertEqual(order["cpus"], 8)
        with self.assertRaisesRegex(ValueError, "Already attempted"):
            self.approve()
        self.sbatch.assert_not_called()
        self.complete("verify")
        self.assertEqual(fgkey.checked(self.run, "verify")[1], self.job)
        queue.save(self.run / "prepare.order", dict(self.prepare, cpus=12))
        with self.assertRaisesRegex(ValueError, "Changed preparation"):
            fgkey.checked(self.run, "verify")

    def test_no_approval_closes_then_falls_back(self):
        self.assertIsNone(self.wait())
        self.assertFalse((self.run / "verify.order").exists())
        with self.assertRaisesRegex(ValueError, "retiring"):
            self.approve()
        self.sbatch.assert_not_called()
        self.complete("prepare", unused=True)
        self.assertEqual(self.approve()["job"], "72")
        self.sbatch.assert_called_once()
        order = queue.read(self.run / "verify.order")
        self.assertNotIn("prepare", order)
        self.assertEqual(order["cpus"], 8)

    def test_generation_pins_the_nested_job_and_order(self):
        queue.save(self.run / "generate.order", dict(request=queue.digest(self.request), cpus=2))
        self.job.update(name="fgk-generate-" + self.run.name, cpus=2)
        queue.save(self.run / "prepare.job", {"job": "52"})
        self.complete("generate", prepare={"job": "52", "seal": queue.digest(self.prepare)})
        fgkey.checked(self.run, "generate")
        queue.save(self.run / "prepare.job", {"job": "99"})
        with self.assertRaisesRegex(ValueError, "changed preparation"):
            fgkey.checked(self.run, "generate")
        queue.save(self.run / "prepare.job", {"job": "52"})
        (self.run / "prepare.order").unlink()
        with self.assertRaisesRegex(ValueError, "changed preparation"):
            fgkey.checked(self.run, "generate")

    def test_late_approval_and_timeout_are_mutually_exclusive(self):
        meet = Barrier(2, timeout=10)

        def approve():
            meet.wait()
            try:
                return self.approve()["job"]
            except ValueError:
                return None

        with ThreadPoolExecutor(max_workers=1) as pool:
            approval = pool.submit(approve)
            meet.wait()
            order = self.wait()
        self.assertEqual(order is None, (self.run / "prepare.closed").exists())
        self.assertEqual(approval.result(), None if order is None else "51")
        self.sbatch.assert_not_called()

    def test_no_sources_end_wait_but_cannot_authorize(self):
        queue.save(self.run / "generate.json", {"rows": [{"status": "needs_gpt"}]})
        with patch.object(overlap.time, "sleep", side_effect=AssertionError):
            self.assertIsNone(overlap.wait_for_review(self.run, self.prepare, "51", 300))
        self.assertFalse((self.run / "verify.order").exists())

    def test_fail_closed_on_ambiguous_job(self):
        for field, bad in (("state", "unconfirmed"), ("state", "COMPLETING"),
                           ("partition", "other"), ("name", "different"), ("account", "other")):
            with self.subTest(field=field, bad=bad), patch.dict(self.job, {field: bad}):
                with self.assertRaises(ValueError):
                    self.approve()
        self.sbatch.assert_not_called()
        self.assertFalse((self.run / "verify.order").exists())
        self.job["state"] = "FAILED"
        self.assertEqual(self.approve()["job"], "72")

    def test_worker_rejects_changed_approval(self):
        self.approve()
        path = self.run / "verify.order"
        order = queue.read(path)
        for key, value in [("cpus", 16), ("request", "x"), ("sources", {"worker.py": "x"}),
                           ("phase", "prepare"), ("verify_revision", "d" * 40)]:
            queue.save(path, dict(order, **{key: value}))
            with self.subTest(field=key), self.assertRaisesRegex(ValueError, "Changed preparation"):
                self.wait()
        queue.save(path, order)
        queue.save(self.run / "verify.job", {"job": "123"})
        with self.assertRaisesRegex(ValueError, "Changed preparation"):
            self.wait()

    def test_resume_failed_after_release_preserves_original_allocation(self):
        gen = {"rows": []}
        queue.save(self.run / "generate.json", gen)
        self.approval.update(generation=queue.digest(gen))
        self.approve()
        self.job.update(state="FAILED")
        receipt = fgkey.submit(self.run, "verify", resume_at=self.request["revision"], **self.approval)
        self.assertEqual(receipt["job"], "72")
        self.assertEqual(self.sbatch.call_count, 3)  # Two git pin checks, then one ordinary job.
        self.assertEqual(queue.read(self.run / "verify.order")["failures"][0]["allocation"], self.job)
        self.assertTrue((self.run / "failed-verifications/51/verify.order").is_file())
        self.assertNotIn("prepare", queue.read(self.run / "verify.order"))

    def test_competing_approvals(self):
        def once(_):
            try:
                return self.approve()["job"]
            except ValueError:
                return "refused"
        with ThreadPoolExecutor(max_workers=4) as pool:
            self.assertCountEqual(pool.map(once, range(4)), ["51"] + 3 * ["refused"])
        self.assertEqual(self.wait()["review"], self.approval["review"])
        self.sbatch.assert_not_called()

    def test_keep_registered_build(self):
        seed = "d" * 64
        self.request["project_build"] = seed
        self.prepare.update(project_build=seed, request=queue.digest(self.request))
        queue.save(self.run / "request.json", self.request)
        queue.save(self.run / "prepare.order", self.prepare)
        with self.assertRaisesRegex(ValueError, "pinned"):
            fgkey.submit(self.run, "verify", project_build="e" * 64, **self.approval)
        self.approve()
        self.assertEqual(self.wait()["project_build"], seed)

    def test_candidate_bytes_and_exclusions(self):
        project = self.root / "project"
        (project / "FgTrial").mkdir(parents=True)
        (self.run / "candidates").mkdir()
        path = self.run / "candidates/t1.lean"
        path.write_bytes(b"changed")
        hashes = {"t1": queue.sha(b"inspected"), "t2": queue.sha(b"excluded")}
        gen = dict(prepare={"job": "51", "seal": queue.digest(self.prepare)}, rows=[
            dict(id=name, source=h, unit="Unit" + name) for name, h in hashes.items()])
        queue.save(self.run / "generate.json", gen)
        self.approval.update(generation=queue.digest(gen), review=queue.digest(hashes))
        self.approve()
        order = self.wait()
        with patch.dict(os.environ, SLURM_JOB_ID="51"):
            with self.assertRaisesRegex(ValueError, "invalid_review"):
                verify.reviewed_files(self.run, dict(order, review="wrong"), project)
            with self.assertRaisesRegex(ValueError, "candidate_changed"):
                verify.reviewed_files(self.run, order, project)
            (self.run / "diagnostics").rmdir()
            path.write_bytes(b"inspected")
            rows, included = verify.reviewed_files(self.run, order, project)
        self.assertEqual(rows[1]["status"], "excluded")
        self.assertEqual(included, rows[:1])
        self.assertEqual([p.name for p in (project / "FgTrial").iterdir()], ["Unitt1.lean"])

    def generate(self, submit, reply, *, admitted=True):
        def admit(batch, issues, project, revision, dispatch):
            if not admitted:
                raise ValueError("gate")
            return {}, dispatch({})

        with patch("geyserkey.intake.admit", side_effect=admit), \
                patch.object(worker, "METRICS", self.root), \
                patch.object(clients, "moonshot", side_effect=reply), \
                patch.object(clients, "codex", side_effect=AssertionError):
            return worker.generate(self.run, self.request, self.batch, 2, submit)

    def test_start_after_admission_parallel_to_both_api_slots(self):
        barrier = Barrier(3, timeout=10)

        def prepare(run, phase):
            self.assertEqual(phase, "prepare")
            self.assertEqual(len(queue.read(run / "schedule.json")), 2)
            barrier.wait()
            return {"job": "51", "seal": queue.digest(self.prepare)}

        def reply(*args):
            barrier.wait()
            return dict(complete=True, answer="NEEDS_GPT")

        submit = Mock(side_effect=prepare)
        with self.assertRaisesRegex(ValueError, "gate"):
            self.generate(submit, reply, admitted=False)
        submit.assert_not_called()
        gen = self.generate(submit, reply)
        submit.assert_called_once_with(self.run, "prepare")
        self.assertEqual(gen["prepare"], {"job": "51", "seal": queue.digest(self.prepare)})
        self.assertEqual([r["status"] for r in gen["rows"]], ["needs_gpt", "needs_gpt"])

    def test_submission_error_never_repeats_or_loses_generation(self):
        submit = Mock(side_effect=TimeoutError("private diagnostic"))
        gen = self.generate(submit, lambda *args: dict(complete=True, answer="NEEDS_GPT"))
        submit.assert_called_once_with(self.run, "prepare")
        self.assertEqual(gen["prepare"], {"error": "TimeoutError"})
        self.assertEqual(len(gen["rows"]), 2)

    def test_archive_measures_only_active_overlap(self):
        archive = self.root / "archive"
        archive.mkdir()
        row = dict(id="t1", key="k", source="s", client="kimi", status="review")
        gen = dict(admission={}, submitted=1, started=2, ended=22, route="fixture",
                   rows=[row], prepare={"job": "51"})
        self.approval["generation"] = queue.digest(gen)
        with patch.object(fgkey.time, "time", return_value=32):
            self.approve()
        timing = dict(stage=2, dependencies=6, wait_for_review=14, parallel_checks=1)
        audit = dict(rows=[dict(row, status="verified")], timing=timing, pin="pin",
                     source="s", parallel=1, submitted=5, started=10, ready=18, ended=41,
                     reviewed_at=32, build_cache=None)
        (self.run / "prepare-driver").mkdir()
        with patch.object(report, "METRICS", archive):
            record = report.finish(self.run, gen, {}, lambda *_: (audit, self.job), True)
        self.assertFalse((self.run / "prepare-driver").exists())
        self.assertEqual(record["verification"]["overlap_s"], 8)
        summary = report.batch_summary([record, {"rows": [row]}], 2)
        self.assertEqual(summary["median_overlap_s"], 8)
        self.assertEqual(summary["median_wait_for_review_s"], 14)
        self.assertEqual(summary["median_latency_s"], 40)
        self.assertEqual(summary["timed"], 1)
        self.assertEqual(summary["partial_skipped"], 2)
