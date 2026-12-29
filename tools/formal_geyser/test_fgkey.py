"""Offline checks for the guided translation adapter. No model call or submission."""

import copy
import csv
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import fgkey
from geyserkey import clients, measure, queue, references, report, verify, worker

HERE = Path(__file__).resolve().parent


class ResumeVerificationTests(unittest.TestCase):
    def setUp(self):
        d = TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.run = Path(d.name) / ("a" * 24)
        for folder in ("candidates", "diagnostics", "verify-driver"):
            (self.run / folder).mkdir(parents=True)
        self.req = dict(project=d.name, revision="1" * 40, mode="paper", batch=queue.digest({}))
        self.rev = "2" * 40
        self.file = self.run / "candidates" / "lemma.lean"
        self.file.write_bytes(b"checked")
        gen = dict(rows=[dict(id="lemma", source=queue.sha(self.file.read_bytes()))])
        self.extra = dict(generation=queue.digest(gen), exclude=[], review="3" * 64)
        self.old = dict(run=self.run.name, phase="verify", request=queue.digest(self.req), **self.extra)
        for name, data in [("verify.order", self.old), ("verify.job", {"job": "51"}),
                           ("batch.json", {}), ("generate.json", gen)]:
            queue.save(self.run / name, data)
        self.job = dict(job="51", state="FAILED", partition="cpu", account="yushilingroup",
                        name="fgk-verify-" + self.run.name)
        self.enterContext(patch.object(fgkey, "state", return_value=self.job))
        self.git = self.enterContext(patch.object(fgkey.subprocess, "run", return_value=SimpleNamespace(returncode=0)))

    def resume(self):
        fgkey.resume_verification(self.run, self.req, self.rev, self.extra)

    def test_build_pin(self):
        seed = dict(path="registered", sha256="a" * 64)
        staged = dict(env="same", build=None)
        original = dict(env="same", build=seed)
        self.assertEqual(verify.project_build(staged, original, "a" * 64), original)
        self.assertIsNone(staged["build"])
        for invalid in (staged, dict(original, env="different"), dict(original, build=dict(seed, sha256="b"*64))):
            with self.assertRaisesRegex(ValueError, "Unregistered"):
                verify.project_build(staged, invalid, "a" * 64)

    def test_preserves_failure(self):
        self.resume()
        saved = self.run / "failed-verifications/51"
        self.assertEqual(queue.read(saved / "verify.order"), self.old)
        self.assertEqual(self.extra["failures"][0]["order"], queue.digest(self.old))
        self.assertEqual(self.extra["failures"][0]["revision"], self.req["revision"])
        self.assertEqual(self.extra["verify_revision"], self.rev)
        self.assertEqual(self.file.read_bytes(), b"checked")
        self.assertFalse((self.run / "verify.job").exists())
        self.assertEqual(self.git.call_count, 2)

    def test_refuse_unconfirmed_or_finished(self):
        for state in ("unconfirmed", "absent", "RUNNING", "PENDING", "COMPLETED"):
            self.job["state"] = state
            with self.subTest(state=state), self.assertRaises(ValueError):
                self.resume()
        self.job["state"] = "FAILED"
        queue.save(self.run / "verify.json", {})
        with self.assertRaises(ValueError):
            self.resume()
        self.assertTrue((self.run / "verify.job").is_file())

    def test_reject_changed_inputs(self):
        for key, value in (("generation", "changed"), ("review", "changed"), ("exclude", ["lemma"])):
            with patch.dict(self.extra, {key: value}), self.assertRaises(ValueError):
                self.resume()
        self.rev = "HEAD"
        with self.assertRaises(ValueError):
            self.resume()
        self.rev = "4" * 40
        self.git.return_value = SimpleNamespace(returncode=1)
        with self.assertRaisesRegex(ValueError, "descendant"):
            self.resume()
        self.file.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "Candidate"):
            self.resume()
        self.assertTrue((self.run / "verify.order").exists())


def packet(*ids):
    return dict(mode="calibration", imports=["Init"],
                tasks=[dict(id="t" + str(i), family="identity", binders="(x : Nat)",
                            statement=f"x + {i} = x + {i}", proof_by_gpt="Use reflexivity.")
                       for i in ids])


class Scratch(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)


class RunSelectionTests(Scratch):
    def setUp(self):
        super().setUp()
        self.archive = self.root / "metrics"
        self.archive.mkdir()
        self.state = self.root / "state"
        self.state.mkdir()
        self.args = SimpleNamespace(action="stats", mode="paper", prices=None,
                                    run_list=self.root / "runs.txt", csv=None)
        self.a, self.b = "a" * 24, "b" * 24
        for i, run in enumerate([self.a, self.b], 1):
            row = dict(run=run, id="goal", key="k", client="kimi" if i == 1 else "codex",
                       first_client="kimi", status="lean_error" if i == 1 else "verified",
                       attempt=i, previous=self.a if i == 2 else None, handoff=i == 2,
                       prompt_sha256="hash", started=i, ended=i + 1, block=23, family="orbit")
            queue.save(self.archive / (run + ".json"),
                       dict(mode="paper", run=run, rows=[row], generation_job=dict(job=i)))
        self.enterContext(patch.object(report, "METRICS", self.archive))

    def read(self, *ids):
        self.args.run_list.write_text("\n".join(ids) + "\n", encoding="utf8")
        return report.history(self.state, self.args)

    def test_only_requested_runs(self):
        other = "c" * 24
        (self.archive / (other + ".json")).write_text("invalid unrelated archive")
        (self.state / other).mkdir()
        (self.state / other / "request.json").write_text("invalid unrelated request")
        self.args.csv = self.root / "table.csv"
        result = self.read(self.b, "", self.a)
        self.assertEqual(result["selected_runs"], 2)
        self.assertEqual(result["unfinished"], [])
        self.assertEqual(result["total"]["verified"], 1)
        self.assertEqual(result["total"]["handoffs_solved"], 1)
        self.assertIsNone(result["total"]["worker_s_per_verified"])
        with self.args.csv.open(newline="") as f:
            self.assertEqual([r["run"] for r in csv.DictReader(f)], [self.a, self.b])
        self.args.csv = None
        self.args.through_block = 22
        self.assertEqual(self.read(self.a, self.b)["total"]["attempts"], 0)

    def test_invalid_selection(self):
        for ids in [[], [self.a, self.a], ["../" + self.a], [self.a + " " + self.b],
                    ["f" * 24], [self.b]]:
            with self.subTest(ids=ids), self.assertRaises(ValueError):
                self.read(*ids)
        self.args.mode = "calibration"
        with self.assertRaisesRegex(ValueError, "mode"):
            self.read(self.a)

    def test_archive_identity(self):
        p = self.archive / (self.a + ".json")
        wrong = queue.read(p)
        wrong["rows"][0]["run"] = self.b
        queue.save(p, wrong)
        with self.assertRaisesRegex(ValueError, "inconsistent rows"):
            self.read(self.a)
        p.unlink()
        p.symlink_to(self.archive / (self.b + ".json"))
        with self.assertRaisesRegex(ValueError, "Missing archived run"):
            self.read(self.a)


class ImportCacheTests(Scratch):
    def test_build_floor_for_small_batches(self):
        req = dict(cpus=32, build_cpus=16, client_cpus=2)
        self.assertEqual(fgkey.verification_cpus(req, 1), 16)
        self.assertEqual(fgkey.verification_cpus(req, 24), 24)
        self.assertEqual(fgkey.verification_cpus(req, 64), 32)
        self.assertEqual(fgkey.cpu_count(req, "generate"), 2)

    def test_verification_bounds_and_old_requests(self):
        self.assertEqual(fgkey.verification_cpus(dict(cpus=32), 2), 4)
        self.assertEqual(fgkey.verification_cpus(dict(cpus=2), 6), 2)
        for floor in (0, 9):
            with self.assertRaisesRegex(ValueError, "Build CPUs"):
                fgkey.verification_cpus(dict(cpus=8, build_cpus=floor), 1)

    def test_reuse_and_eviction(self):
        prior = self.root / "build-cache"
        prior.mkdir()
        queue.save(prior / "index.json", dict(key="a"*64))
        def use(k):
            return verify.import_slot(self.root, k*64)
        self.assertEqual(use("b")[1], 1)
        self.assertEqual(use("a"), (self.root, 0))
        c = use("c")
        d = use("d")
        self.assertEqual(use("e")[1], 1)
        self.assertEqual(use("c"), c)
        self.assertEqual(use("d"), d)
        self.assertEqual(use("b")[1], 0)
        self.assertEqual(len(list(self.root.glob("slot-*"))), verify.IMPORT_SLOTS - 1)

    def test_simultaneous_batches(self):
        with ThreadPoolExecutor(max_workers=8) as pool:
            slots = list(pool.map(lambda k: verify.import_slot(self.root, k*64), "abcd"*4))
        self.assertEqual(len(set(slots)), 4)
        self.assertEqual(slots[:4]*4, slots)

    def test_invalid_cache_index(self):
        queue.save(self.root / "slots.json", [["a"*64, -1]])
        with self.assertRaises(ValueError):
            verify.import_slot(self.root, "a"*64)
        with self.assertRaises(ValueError):
            verify.import_slot(self.root, "../")


class ReservationTests(Scratch):
    def assign(self, numbers, run, **options):
        return queue.assign(self.root, packet(*numbers), run, **options)

    def test_cross_submission_ratio(self):
        rows = []
        for a, b in [(0, 1), (1, 7), (7, 8), (8, 21)]:
            rows.extend(self.assign(range(a, b), str(a)))
        for start in range(0, 21, 3):
            block = rows[start:start + 3]
            self.assertCountEqual([r["client"] for r in block], ["codex", "kimi", "codex-kimi"])
            self.assertEqual({r["distribution"] for r in block}, {"1:1:1"})
            self.assertEqual(len({r["seed"] for r in block}), 1)
            self.assertEqual({r["block"] for r in block}, {start // 3 + 1})

    def test_policy_transition_finishes_legacy_block(self):
        ledger = self.root / "assignments.json"
        old = dict(blocks=5, remaining=["codex"], seed="old")
        queue.save(ledger, dict(ids={}, owners={}, pools=dict(calibration=old)))
        last, *fresh = self.assign(range(4), "x")
        self.assertEqual((last["distribution"], last["block"], last["client"]), ("2:1:1", 5, "codex"))
        self.assertEqual({r["block"] for r in fresh}, {6})
        self.assertCountEqual([r["client"] for r in fresh], queue.BLOCK)

    def paper(self, *ids):
        b = packet(*ids)
        b.update(mode="paper", issue=20, revision="a"*40)
        for task in b["tasks"]:
            task["item"] = "C-2.5"
        return b

    def test_first_policy(self):
        b = self.paper(0, 1, 2)
        row, *rest = queue.assign(self.root, b, "a"*24)
        self.assertEqual({r["client"] for r in [row, *rest]}, {"kimi"})
        self.assertEqual(row["retry_policy"], queue.FIRST)
        b["tasks"] = b["tasks"][:1]
        for status, run, transfer in [("service_error", "b", False), ("lean_error", "c", True)]:
            queue.save(self.root / (row["run"] + ".json"),
                       dict(run=row["run"], rows=[dict(row, status=status)]))
            with self.assertRaisesRegex(ValueError, "one failed translation"):
                queue.assign(self.root, b, run*24, row["run"], not transfer)
            row, = queue.assign(self.root, b, run*24, row["run"], transfer)
        self.assertEqual((row["first_client"], row["client"], row["attempt"]), ("kimi", "codex", 3))
        with self.assertRaisesRegex(ValueError, "reserved route"):
            queue.assign(self.root, b, "d"*24, row["run"], policy=queue.BALANCED)

    def test_balanced_slot_survives_first(self):
        a, = queue.assign(self.root, self.paper(0), "a"*24, policy=queue.BALANCED)
        dedicated, = queue.assign(self.root, self.paper(1), "b"*24)
        b, c = queue.assign(self.root, self.paper(2, 3), "c"*24, policy=queue.BALANCED)
        self.assertEqual([r["block"] for r in (a, dedicated, b, c)], [1, 2, 1, 1])
        self.assertCountEqual([r["client"] for r in (a, b, c)], queue.BLOCK)
        owner = next(r for r in (a, b, c) if r["client"] == "kimi")
        queue.save(self.root / (owner["run"] + ".json"),
                   dict(run=owner["run"], rows=[dict(owner, status="needs_gpt")]))
        took, = queue.assign(self.root, self.paper({a["id"]: 0, b["id"]: 2, c["id"]: 3}[owner["id"]]),
                             "d"*24, owner["run"], True, policy=queue.FIRST)
        self.assertEqual((took["client"], took["retry_policy"]), ("codex", queue.FIRST))

    def test_four_translations_before_transfer(self):
        b = packet(1, 2, 3)
        b.update(mode="paper", issue=20, revision="a"*40)
        for task in b["tasks"]:
            task["item"] = "C-2.5"
        def reserve(r, **kw):
            return queue.assign(self.root, b, str(r)*24, **kw)
        first = reserve(1, policy=queue.BALANCED)
        pos = next(i for i, t in enumerate(first) if t["client"] == "kimi")
        b["tasks"] = [b["tasks"][pos]]
        row = first[pos]
        for i, reason in enumerate(["lean_error", "service_error", "needs_gpt", "lean_error"], 1):
            queue.save(self.root / (row["run"] + ".json"),
                       dict(run=row["run"], rows=[dict(row, status=reason)]))
            with self.assertRaisesRegex(ValueError, "translation four"):
                reserve(i+1, retry=row["run"], handoff=True)
            row, = reserve(i+1, retry=row["run"])
            self.assertEqual(row["client"], "kimi")
        queue.save(self.root / (row["run"] + ".json"),
                   dict(run=row["run"], rows=[dict(row, status="lean_error")]))
        with self.assertRaisesRegex(ValueError, "Codex handoff"):
            reserve(6, retry=row["run"])
        last, = reserve(6, retry=row["run"], handoff=True)
        self.assertEqual((last["client"], last["attempt"], last["block"]), ("codex", 6, 1))

    def test_sequential_pass_and_censoring(self):
        def chain(key, *statuses):
            return [dict(key=key, attempt=i, status=s, first_client="kimi", client="kimi")
                    for i, s in enumerate(statuses, 1)]
        rows = (chain("a", "verified") + chain("b", "service_error", "lean_error", "verified")
                + chain("c", "lean_error", "lean_error", "needs_gpt", "verified"))
        a, b, c, d = measure.pass_curves(rows)["kimi"]["rounds"]
        self.assertEqual((a["conditional"], b["conditional"], c["conditional"]), (0.333333, .5, 0))
        self.assertEqual((b["cumulative"], d["cumulative"]), (0.666667, 1))
        self.assertEqual(measure.pass_curves(rows, count_calls=True)["kimi"]["rounds"][1]["new_pass"], 0)
        rows[-1]["client"] = "codex"
        last = measure.pass_curves(rows)["kimi"]["rounds"][-1]
        self.assertIsNone(last["cumulative"])
        self.assertEqual((last["incomplete"], last["lower"], last["upper"]), (1, .666667, 1))

    def test_preflight_has_no_reservations(self):
        self.assertIsNone(self.assign(range(4), "a", preview=True))
        self.assertFalse((self.root / "assignments.json").exists())
        self.assign(range(4), "b")
        with self.assertRaises(ValueError):
            self.assign([1], "c", preview=True)

    def test_competing_requests(self):
        def reserve(i):
            try:
                return self.assign([0, i], str(i))
            except ValueError:
                return None

        with ThreadPoolExecutor(max_workers=4) as pool:
            self.assertEqual(sum(bool(v) for v in pool.map(reserve, range(1, 9))), 1)
        book = queue.read(self.root / "assignments.json")
        self.assertEqual(len(book["owners"]), 2)
        self.assertEqual(len(book["pools"]["calibration"]["remaining"]), 1)

    def test_atomic_duplicate_and_alias(self):
        self.assign([1], "a")
        snap = (self.root / "assignments.json").read_bytes()
        other = packet(2, 1)
        other["tasks"][1].update(id="renamed", statement=" x + 1  =  x + 1 ", proof_by_gpt="Refl.")
        with self.assertRaises(ValueError):
            queue.assign(self.root, other, "b")
        self.assertEqual(snap, (self.root / "assignments.json").read_bytes())
        self.assign([2], "c")

    def test_transfer_chain(self):
        rows = self.assign(range(4), "a")
        for i, row in enumerate(rows):
            if row["client"] == "codex":
                with self.assertRaises(ValueError):
                    self.assign([i], "b", retry="a", handoff=True)
                continue
            handed, = self.assign([i], "b", retry="a", handoff=True)
            self.assertEqual((handed["client"], handed["attempt"]), ("codex", 2))
            with self.assertRaises(ValueError):
                self.assign([i], "c", retry="a", handoff=True)
            repair, = self.assign([i], "d", retry="b")
            self.assertEqual((repair["client"], repair["attempt"]), ("codex", 3))
            self.assertEqual(repair["first_client"], row["client"])
        self.assertEqual(self.assign([4], "e")[0]["block"], 2)

    def test_terminal_receipt_and_identity(self):
        b = packet(1)
        r = dict(client="kimi", key=queue.identity(b["tasks"][0]))
        for status in ("review", "compiled", "verified", "rejected", "checking", "check_error"):
            with self.assertRaises(ValueError):
                queue.check_repair(b, {"t1": dict(r, status=status)}, True)
        queue.check_repair(b, {"t1": dict(r, status="lean_error")}, True)
        r.update(status="needs_gpt")
        with self.assertRaises(ValueError):
            queue.check_repair(b, {"t1": dict(r, client="codex")}, True)
        with self.assertRaises(ValueError):
            queue.check_repair(b, {"t1": dict(r, key="different")}, False)


class BoundaryTests(Scratch):
    def test_one_connection_failure_leaves_other_translators_running(self):
        b = packet(1, 2, 3)
        schedule = queue.assign(self.root, b, "fake")
        calls = []
        def direct(client, prompt, timeout):
            calls.append(client)
            if client == "kimi":
                return dict(complete=False, error="connection_timeout")
            return dict(complete=True, answer="by rfl")
        def admit(batch, issues, project, revision, dispatch):
            return {}, dispatch({})
        request = dict(timeout=600, python="stub", group="test", revision="a"*40,
                       project=str(self.root), issues=None, concurrency=2, site_concurrency=1)
        with patch("geyserkey.intake.admit", side_effect=admit), \
                patch.object(worker, "assign", return_value=schedule), \
                patch.object(clients, "moonshot", side_effect=direct), \
                patch.object(clients, "codex", return_value=dict(complete=True, answer="by rfl")), \
                patch.object(clients.socket, "create_connection") as probe:
            gen = worker.generate(self.root, request, b, 2)
            probe.assert_not_called()
        self.assertCountEqual(calls, ["kimi", "codex-kimi"])
        self.assertEqual(gen["route"], "official_proxy")
        self.assertEqual({r["client"]: r["status"] for r in gen["rows"]},
                         {"kimi": "service_error", "codex-kimi": "review", "codex": "review"})
        self.assertEqual(len(list((self.root/"candidates").glob("*.lean"))), 2)

    def test_missing_or_repeated_mathematics(self):
        for change in [dict(proof_by_gpt=""), dict(statement=""), dict(unreviewed="x"),
                       dict(id="../bad"), dict(item="unindexed")]:
            b = packet(1)
            b["tasks"][0].update(change)
            with self.assertRaises(ValueError):
                queue.validate(b)
        with self.assertRaises(ValueError):
            queue.validate(packet(1, 1))
        b = packet(0)
        queue.validate(b)
        self.assertIn("NEEDS_GPT", queue.prompt(b, b["tasks"][0]))

    def test_reference_distinct_from_proof(self):
        b = packet(11)
        b["setup"] = "variable (s : Nat)"
        unit, src = queue.candidate(b, b["tasks"][0], "by rfl")
        self.assertEqual(src.count(b["tasks"][0]["statement"]), 2)
        spec, theorem = queue.targets(unit)
        self.assertEqual(spec["theorem"], theorem["statement"])
        amended = references.explicit_reference(src)
        self.assertIn("def expected (s : Nat)", amended)
        self.assertEqual(src.split("theorem candidate")[1], amended.split("theorem candidate")[1])

    def test_output_gate(self):
        for text in ("by sorry", "by admit", "by native_decide", "by run_tac x", "by rfl\n#check x",
                     "by trivial\naxiom bad : False", "theorem t : True := by trivial", "reasoning"):
            self.assertIsNone(queue.proof_term(text)[1])
        self.assertEqual(queue.proof_term("NEEDS_GPT"), ("needs_gpt", None))
        self.assertEqual(queue.proof_term("by\n  rfl"), ("review", "by\n  rfl"))

    def test_cpu_only(self):
        env = dict(SLURM_JOB_ID="1", SLURM_JOB_PARTITION="cpu", SLURMD_NODENAME="cu090",
                   SLURM_CPUS_PER_TASK="4")
        with (patch("socket.gethostname", return_value="cu090"),
              patch("os.sched_getaffinity", return_value={0, 1})):
            with patch.dict(os.environ, env, clear=True):
                self.assertEqual(clients.allocation(), 2)
            for update in [dict(SLURM_JOB_ID=""), dict(SLURM_JOB_PARTITION="gpu"),
                           dict(SLURMD_NODENAME="mu012"), dict(https_proxy="set")]:
                with patch.dict(os.environ, {**env, **update}, clear=True), self.assertRaises(ValueError):
                    clients.allocation()

    def test_short_queue_compatibility(self):
        with patch.object(clients, "allocation", return_value=2), patch("subprocess.run") as run:
            run.return_value.returncode = 0
            for caps, expected in [(b"--qos {cpu-short}", ("--qos", "cpu-short")), (b"", ())]:
                clients.short_queue.cache_clear()
                run.return_value.stdout = caps
                self.assertEqual(clients.short_queue("python"), expected)
                self.assertEqual(run.call_args.args[0][-2:], ["plan", "--help"])
        clients.short_queue.cache_clear()

    def test_maximum_effort_required(self):
        for client in clients.EFFORT:
            with patch.dict(clients.EFFORT, {client: "high"}):
                with self.assertRaisesRegex(ValueError, "maximum_effort_required"):
                    clients.configuration(client, self.root, {}, "codex")

    def test_official_endpoints(self):
        for client in ("kimi", "codex-kimi"):
            env = {}
            args = clients.configuration(client, self.root, env, "codex")
            cfg = (self.root / "config.toml").read_text()
            self.assertIn("https://api.moonshot.cn/v1", cfg)
            self.assertNotIn("clash", cfg.lower())
            self.assertNotIn("HPC_MOONSHOT_KEY", env)
            if client == "kimi":
                self.assertIn('support_efforts = ["max"]', cfg)
                self.assertIn('default_effort = "max"', cfg)
                self.assertIn('\neffort = "max"', cfg)
                self.assertIn("tools: []", (self.root / "translate.md").read_text())
            else:
                self.assertIn('model_reasoning_effort = "xhigh"', cfg)
                self.assertIn("--no-subagents", args)
                self.assertIn("shell_tool = false", cfg)

    def test_invalid_events(self):
        for raw in ([{"type": "turn.started"}, {"type": "turn.failed"}],
                    [{"type": "turn.started"}, {"type": "item.completed",
                                                "item": {"type": "command_execution"}}]):
            with self.assertRaises(ValueError):
                clients.parse_events("codex-kimi", "\n".join(map(json.dumps, raw)))
        with self.assertRaises(ValueError):
            clients.parse_events("kimi", '{"role":"tool"}')

    def test_usage_buckets(self):
        data = {"step": 1, "finishReason": "stop", "usage": {
            "inputCacheRead": 7, "inputOther": 3, "inputCacheCreation": 5, "output": 2}}
        path = self.root / "wire.jsonl"
        path.write_text(json.dumps(data) + "\n")
        self.assertEqual(clients.kimi_usage(self.root)["input_tokens"], 15)
        path.write_text(path.read_text() * 2)
        self.assertEqual(clients.kimi_usage(self.root), {})
        counters = clients.usage(dict(prompt_tokens=20, output_tokens=2,
                                      input_tokens_details={"cached_tokens": 11}))
        self.assertEqual(counters["cached_tokens"], 11)
        self.assertIsNone(counters["write_tokens"])
        self.assertIsNone(counters["reasoning_tokens"])
        self.assertEqual(clients.usage({"output_tokens_details": {"reasoning_tokens": 18}})
                         ["reasoning_tokens"], 18)
        self.assertIsNone(clients.usage(dict(input_tokens=True))["input_tokens"])


class EvidenceTests(Scratch):
    def test_partial_costs(self):
        row = dict(model=measure.ASTRA, input_tokens=100000, output_tokens=1000)
        self.assertEqual(measure.reference(row)["uncached_reference"], 0.84)
        self.assertIsNone(measure.reference(row)["list_estimate"])
        row.update(cached_tokens=50000)
        self.assertEqual(measure.reference(row)["read_adjusted_reference"], 0.46)
        self.assertIsNone(measure.reference(row)["list_estimate"])
        row.update(write_tokens=5000)
        self.assertEqual(measure.reference(row)["list_estimate"], 0.47)
        row.update(model=clients.KMODEL)
        self.assertEqual(measure.reference(row)["list_estimate"], 0.11)
        row.update(cached_tokens=100001)
        self.assertIsNone(measure.reference(row)["list_estimate"])
        self.assertEqual(measure.reference({}), {})

    def test_concurrency(self):
        rows = [dict(start=2, dt=1), dict(start=3, dt=1), dict(start=2, dt=0.5), dict()]
        self.assertEqual(measure.interval_peak(rows, "start", "dt"),
                         dict(peak=2, measured=3, attempts=4))

    def test_pairing(self):
        a = dict(run="a", key="key", client="kimi", first_client="kimi", id="task",
                 status="lean_error", attempt=1, started=0, ended=1, prompt_sha256="x")
        b = dict(a, run="b", client="codex", previous="a", handoff=True, attempt=2,
                 started=2, ended=3, status="verified")
        self.assertTrue(measure.compare([a, b])[0]["same_prompt"])
        for invalid in [dict(started=0.75), dict(id="different"), dict(handoff=False), dict(attempt=3)]:
            with self.assertRaises(ValueError):
                measure.compare([a, {**b, **invalid}])
        with self.assertRaises(ValueError):
            measure.compare([a, a, b])

    def test_checked_requires_log_and_source(self):
        run = self.root
        req = dict(cpus=4, batch=queue.digest(packet(1)))
        order = dict(request=queue.digest(req))
        slurm = dict(state="COMPLETED", exit="0:0", partition="cpu", node="cu001",
                     account="yushilingroup", cpus=4, job="17", name="fgk-generate-" + run.name)
        gen = dict(phase="generate", run=run.name, node=slurm["node"], job="17", seal=queue.digest(order))
        for path, data in [("request.json", req), ("generate.order", order), ("generate.json", gen),
                           ("batch.json", packet(1))]:
            queue.save(run / path, data)
        log = run / "17.log"
        log.write_text("")
        with patch.object(fgkey, "state", return_value=slurm):
            with self.assertRaises(ValueError):
                fgkey.checked(run, "generate")
            log.write_text(f"fgkey {run.name} generate 17 {queue.digest(gen)}\n")
            self.assertEqual(fgkey.checked(run, "generate")[0], gen)
            queue.save(run / "batch.json", packet(2))
            with self.assertRaises(ValueError):
                fgkey.checked(run, "generate")

    def test_cleanup_preserves_separate_archive(self):
        run = self.root / ("0" * 24)
        run.mkdir()
        archive = self.root / "archive"
        archive.mkdir()
        queue.save(run / "request.json", dict(mode="calibration", issue=None, revision="a"))
        for name in ("candidates", "generate-driver", "diagnostics"):
            (run / name).mkdir()
        (run / "batch.json").write_text("private")
        (run / "attempts").symlink_to(archive)
        gen = dict(admission=dict(), rows=[dict(id="one", key="a", client="kimi", status="timeout")])
        with patch.object(report, "METRICS", archive):
            record = report.finish(run, gen, {}, None, True)
            saved = archive / (run.name + ".json")
            self.assertEqual(queue.read(saved), record)
            self.assertFalse((run / "batch.json").exists())
            self.assertFalse((run / "candidates").exists())
            self.assertTrue((run / "attempts").is_symlink())
            changed = copy.deepcopy(gen)
            changed["rows"][0]["status"] = "verified"
            with self.assertRaises(ValueError):
                report.finish(run, changed, {}, None, True)
            self.assertEqual(queue.read(saved), record)


if __name__ == "__main__":
    unittest.main()
