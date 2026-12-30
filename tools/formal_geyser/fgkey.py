#!/usr/bin/env python3
"""Submit guided translations to remote APIs and run Lean on Slurm CPU nodes."""

import argparse
import json
import os
from pathlib import Path
import re
import secrets
import shlex
import shutil
import subprocess
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from geyserkey import overlap
from geyserkey.queue import (BALANCED, FIRST, METRICS, RUN, SHA, assign, check_repair, digest, locked, read,
                             require, save, sha, validate)

HOME = Path.home()
STATE = HOME / ".local/state/formal-geyserkey/v1"
PYTHON = HOME / ".local/share/formal-geyserkey/env/bin/python"
PREFIX = HERE / "geyserkey"
FAILED = {"FAILED", "TIMEOUT", "NODE_FAIL", "OUT_OF_MEMORY", "PREEMPTED"}


def private(folder):
    folder.mkdir(mode=0o700, parents=True, exist_ok=True)
    st = folder.lstat()
    require(folder.is_dir() and not folder.is_symlink() and st.st_uid == os.getuid()
            and not st.st_mode & 0o077, "Expected a private scheduler directory")
    return folder


def get(name):
    require(RUN.fullmatch(name), "Expected a run ID")
    run = STATE / name
    require(run.is_dir() and not run.is_symlink(), "Unknown run")
    return private(run)


def state(run, phase):
    jobfile = run / (phase + ".job")
    if not jobfile.exists():
        return {"state": "unconfirmed" if (run / (phase + ".order")).exists() else "absent"}
    job = read(jobfile)["job"]
    require(re.fullmatch("[0-9]+", job), "Invalid job number")
    output = subprocess.check_output(
        ["sacct", "-nXP", "-j", job, "-o",
         "JobIDRaw,State,ExitCode,NodeList,ElapsedRaw,Partition,Account,AllocCPUS,JobName%45"],
        text=True, timeout=25)
    for line in output.splitlines():
        fields = line.split("|")
        if fields[0] == job:
            _, status, code, node, elapsed, part, account, cpus, name = fields
            return dict(job=job, state=status, exit=code, node=node, seconds=int(elapsed),
                        cpus=int(cpus), partition=part, account=account, name=name)
    return dict(job=job, state="unconfirmed")


def cpu_count(request, phase):
    if phase == "generate":
        return request.get("client_cpus", request["cpus"])
    return request["cpus"]


def verification_cpus(request, tasks):
    """Lake can build many prerequisites even for a single changed goal."""
    limit = request["cpus"]
    floor = request.get("build_cpus", 1)
    require(1 <= floor <= limit <= 32, "Build CPUs must be within the verification limit")
    return min(limit, max(4, tasks, floor))


def allocation_name(run, phase, order, job):
    if phase == "verify" and "prepare" in order:
        overlap.check_release(run, read(run / "prepare.order"), order, job)
        phase = "prepare"
    return f"fgk-{phase}-{run.name}"


def checked(run, phase):
    slurm = state(run, phase)
    require(slurm["state"] == "COMPLETED" and slurm["exit"] == "0:0",
            f"{phase} is {slurm['state']}, no verified receipt")
    record = read(run / (phase + ".json"))
    order = read(run / (phase + ".order"))
    request = read(run / "request.json")
    job = slurm["job"]
    require(record["seal"] == digest(order) and order["request"] == digest(request)
            and record["phase"] == phase and record["run"] == run.name and record["job"] == job
            and slurm["partition"] == "cpu" and slurm["account"] == "yushilingroup"
            and slurm["name"] == allocation_name(run, phase, order, job) and slurm["node"] == record["node"]
            and slurm["cpus"] == order.get("cpus", cpu_count(request, phase)), "Receipt or allocation mismatch")
    lines = (run / (job + ".log")).read_text().splitlines()
    require(f"fgkey {run.name} {phase} {job} {digest(record)}" in lines, "Missing log evidence")
    if phase == "generate" and "job" in record.get("prepare", {}):
        # Never start a second verifier if a live preparation lost its queue files.
        prepared = record["prepare"]
        require((run / "prepare.job").is_file() and (run / "prepare.order").is_file()
                and read(run / "prepare.job") == {"job": prepared["job"]}
                and digest(read(run / "prepare.order")) == prepared["seal"],
                "Missing or changed preparation")
    if (run / "batch.json").is_file():
        require(request["batch"] == digest(read(run / "batch.json")), "Changed batch")
    return record, slurm


def resume_verification(run, request, revision, extra):
    """Under queue.lock, retire a terminal CPU failure without touching the translation."""
    old = read(run / "verify.order")
    job = state(run, "verify")
    require(request["mode"] == "paper" and re.fullmatch("[0-9a-f]{40}", revision),
            "Pin a reviewed paper commit")
    require(job["state"] in FAILED
            and job["name"] == allocation_name(run, "verify", old, job["job"]) and job["partition"] == "cpu"
            and job["account"] == "yushilingroup" and not (run / "verify.json").exists()
            and not (run / "record.json").exists(), "No confirmed failed verification")
    require(old["run"] == run.name and old["phase"] == "verify"
            and old["request"] == digest(request)
            and all(old[k] == extra[k] for k in ("generation", "review", "exclude")),
            "Changed verification order")
    batch, gen = read(run / "batch.json"), read(run / "generate.json")
    require(digest(batch) == request["batch"] and digest(gen) == old["generation"],
            "Original verification inputs changed")
    for row in gen["rows"]:
        if "source" in row:
            path = run / "candidates" / (row["id"] + ".lean")
            require(not path.is_symlink() and sha(path.read_bytes()) == row["source"],
                    "Candidate changed")
    base = old.get("verify_revision", request["revision"])
    git = ["git", "-C", request["project"]]
    require(subprocess.run(git + ["merge-base", "--is-ancestor", base, revision]).returncode == 0
            and subprocess.run(git + ["diff", "--quiet", base, revision, "--", "lean/lean-toolchain",
                                      "lean/lakefile.toml", "lean/lake-manifest.json"]).returncode == 0,
            "Expected a descendant with the same toolchain and package pins")
    previous = dict(allocation=job, order=digest(old), revision=base)
    extra.update(verify_revision=revision, failures=[*old.get("failures", []), previous])
    history = private(run / "failed-verifications") / job["job"]
    history.mkdir(mode=0o700)
    for name in ("verify.job", "verify-driver", "diagnostics", "verify.order"):
        source = run / name
        if source.exists():
            source.rename(history / name)


def preparation(run, request):
    """Check the original allocation before reusing it or falling back to a cold job."""
    order = read(run / "prepare.order")
    job = state(run, "prepare")
    require(order["run"] == run.name and order["phase"] == "prepare"
            and order["request"] == digest(request) and job["state"] != "unconfirmed"
            and job["name"] == "fgk-prepare-" + run.name
            and job["partition"] == "cpu" and job["account"] == "yushilingroup",
            "Unconfirmed preparation. Check the original job")
    if job["state"] == "COMPLETED":
        record, _ = checked(run, "prepare")
        require(record["unused"] is True, "Preparation already used")
        return None
    if job["state"] in FAILED:
        return None
    require(job["state"] in {"PENDING", "CONFIGURING", "RUNNING"}
            and not (run / "prepare.closed").exists(),
            "Preparation is retiring or unconfirmed. Check status before retrying")
    return order, job["job"]


def submit(run, phase, *, resume_at=None, **extra):
    request = read(run / "request.json")
    require(PYTHON.is_file(), "Install the pinned FormalGeyser environment")
    with locked(run):
        path = run / (phase + ".order")
        if resume_at is not None:
            require(phase == "verify" and path.is_file(), "No previous verification")
            resume_verification(run, request, resume_at, extra)
        require(not path.exists(), f"Already attempted. Check status {run.name}")
        if phase in ("prepare", "verify") and request.get("project_build"):
            extra.setdefault("project_build", request["project_build"])
        if phase == "verify" and resume_at is None and (run / "prepare.order").exists():
            live = preparation(run, request)
            if live:
                prepare, job = live
                require(prepare.get("project_build") == extra.pop("project_build", None),
                        "Keep the project build pinned at run time")
                order = overlap.release(prepare, **extra, reviewed_at=time.time())
                # Publish the approval last. The worker never reads candidates before this.
                save(run / "verify.job", {"job": job})
                save(path, order)
                return dict(run=run.name, job=job, phase=phase, directory=str(run), reused=True)
        # Archive exactly the worker sources to avoid following a later checkout
        # while the job is pending. The job loads no modules from the issue input.
        driver = run / (phase + "-driver")
        driver.mkdir(mode=0o700)
        for file in [HERE / "fgkey.py", HERE / "preview.py", *PREFIX.glob("*.py")]:
            destination = driver / file.relative_to(HERE)
            destination.parent.mkdir(mode=0o700, exist_ok=True)
            shutil.copyfile(file, destination)
        inputs = {str(p.relative_to(driver)): sha(p.read_bytes()) for p in driver.rglob("*.py")}
        cpus = cpu_count(request, phase)
        if phase in ("verify", "prepare"):
            cpus = verification_cpus(request, len(read(run / "batch.json")["tasks"]))
        order = dict(run=run.name, request=digest(request), phase=phase, sources=inputs, cpus=cpus,
                     submitted=time.time(), **extra)
        save(path, order)
        cmd = shlex.join([str(PYTHON), "-I", "-B", str(driver / "fgkey.py"), "_work",
                          run.name, phase, digest(order)])
        script = f"""#!/bin/bash
set -eu
umask 077
unset HTTP_PROXY HTTPS_PROXY ALL_PROXY http_proxy https_proxy all_proxy NO_PROXY no_proxy
exec /usr/bin/env -i HOME="$HOME" USER="$USER" PATH=/usr/bin:/bin LANG=C.UTF-8 \\
    SLURM_JOB_ID="$SLURM_JOB_ID" SLURMD_NODENAME="$SLURMD_NODENAME" \\
    SLURM_CPUS_PER_TASK="$SLURM_CPUS_PER_TASK" SLURM_JOB_PARTITION="$SLURM_JOB_PARTITION" \\
    {cmd}
"""
        command = ["sbatch", "--parsable", "--export=HOME,USER", "--no-requeue", "-N1", "-n1",
                   "-A", "yushilingroup", "-p", "cpu", "-q", "cpu-short",
                   "-J", f"fgk-{phase}-{run.name}", "-D", str(run), "-o", str(run / "%j.log"),
                   "-c", str(cpus), "-t", str(request["minutes"])]
        p = subprocess.run(command, input=script, capture_output=True, text=True, timeout=40)
        job = p.stdout.strip().split(";")[0]
        require(p.returncode == 0 and job.isdigit(), f"Unconfirmed submission {run.name}. Check sacct.")
        save(run / (phase + ".job"), {"job": job})
        if phase == "prepare":
            return dict(job=job, seal=digest(order))
        return dict(run=run.name, job=job, phase=phase, directory=str(run))


def start(args):
    batch = read(args.packet)
    validate(batch)
    require((batch["mode"] == "paper") == bool(args.issues), "Paper runs need --issues")
    require(not args.overlap_build or batch["mode"] == "paper", "Only paper runs may overlap builds")
    require(args.project_build is None or (args.overlap_build and SHA.fullmatch(args.project_build)),
            "Pin a paper build with --overlap-build")
    require(1 <= args.build_cpus <= args.cpus <= 32 and 1 <= args.minutes <= 60 and 1 <= args.concurrency <= 16
            and 1 <= args.client_cpus <= 16 and 1 <= args.site_concurrency <= 16 and 30 <= args.timeout < args.minutes * 60 and re.fullmatch(r"[\w.-]{1,64}", args.group),
            "Check job limits and group")
    project = args.project.resolve()
    rev = subprocess.check_output(["git", "-C", str(project), "rev-parse", "HEAD"], text=True).strip()
    require(batch.get("revision", rev) == rev, "Use a checkout at the reviewed revision")
    if args.handoff:
        args.retry = args.handoff
    if args.retry:
        previous = get(args.retry)
        generated, _ = checked(previous, "generate")
        results = {r["id"]: r for r in generated["rows"]}
        if (previous / "verify.order").exists():
            verified, _ = checked(previous, "verify")
            results = {r["id"]: r for r in verified["rows"]}
        check_repair(batch, results, args.handoff)
        require(read(previous / "request.json")["group"] == args.group, "Keep the same group")
    private(METRICS)
    run_id = secrets.token_hex(12)
    # Catch stale retries and duplicates before submitting. The worker performs
    # the authoritative reservation after the task hub has admitted this batch.
    policy = {"kimi-first": FIRST, "balanced": BALANCED}.get(args.policy)
    assign(METRICS, batch, run_id, args.retry, bool(args.handoff), preview=True, policy=policy)
    run = private(private(STATE) / run_id)
    save(run / "batch.json", batch)
    issues = None
    if args.issues:
        raw = args.issues.read_bytes()
        issues = sha(raw)
        (run / "issues.json").write_bytes(raw)
    request = dict(batch=digest(batch), issues=issues, project=str(project), revision=rev,
                   python=sys.executable, cpus=args.cpus, build_cpus=args.build_cpus,
                   client_cpus=args.client_cpus, minutes=args.minutes, timeout=args.timeout,
                   group=args.group, site_concurrency=args.site_concurrency, concurrency=args.concurrency, retry=args.retry, handoff=bool(args.handoff),
                   mode=batch["mode"], issue=batch.get("issue"), policy=policy)
    if args.overlap_build:
        request.update(overlap_build=True, project_build=args.project_build)
    save(run / "request.json", request)
    return submit(run, "generate")


def main():
    os.umask(0o077)
    if len(sys.argv) == 5 and sys.argv[1] == "_work":
        run = get(sys.argv[2])
        phase, seal = sys.argv[3:]
        order = read(run / (phase + ".order"))
        require(order["sources"] == {str(p.relative_to(HERE)): sha(p.read_bytes())
                                     for p in HERE.rglob("*.py")}, "Worker changed")
        from geyserkey.worker import work
        work(run, phase, seal, submit)
        return
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    job = commands.add_parser("run", help="submit a reviewed GPT proof packet")
    job.add_argument("packet", type=Path)
    job.add_argument("--project", "-P", type=Path, default=Path.cwd())
    job.add_argument("--issues", type=Path, help="saved issues matching the pinned paper revision")
    job.add_argument("--cpus", type=int, default=4, help="Lean verification cores")
    job.add_argument("--build-cpus", type=int, default=1,
                     help="minimum allocation for Lean dependencies, at most --cpus")
    job.add_argument("--overlap-build", action="store_true",
                     help="prepare paper imports on a separate CPU allocation during translation")
    job.add_argument("--project-build", metavar="SHA256",
                     help="pin the registered project build for --overlap-build")
    job.add_argument("--client-cpus", type=int, default=2, help="I/O and Moonshot cores")
    job.add_argument("--minutes", type=int, default=15)
    job.add_argument("--concurrency", type=int, default=3, help="maximum concurrent Moonshot API calls")
    job.add_argument("--site-concurrency", type=int, default=4, help="maximum site jobs")
    job.add_argument("--timeout", type=int, default=600, help="model and file timeout in seconds")
    job.add_argument("--group", default="fgkey-bmsz")
    job.add_argument("--policy", choices=("kimi-first", "balanced"),
                     help="new paper tasks use kimi-first by default. Repairs inherit their policy")
    action = job.add_mutually_exclusive_group()
    action.add_argument("--handoff", help="send only failed Kimi tasks from this run to Codex")
    action.add_argument("--retry", help="repaired tasks from one failed run, on their original client")
    for command in ("status", "review", "verify", "result", "clean"):
        p = commands.add_parser(command)
        p.add_argument("id")
        if command == "verify":
            p.add_argument("--project-build", metavar="SHA256",
                           help="use this project's registered lean4hpc dependency build seed")
            p.add_argument("--resume-failed-at", metavar="COMMIT",
                           help="reuse identical candidates after a confirmed failed CPU job")
            p.add_argument("--reviewed", required=True, help="digest of inspected candidate sources")
            p.add_argument("--exclude", action="append", default=[], help="task ID to withhold")
    amend = commands.add_parser("reconcile", help="confirm unchanged proof with explicit section parameters")
    amend.add_argument("id")
    amend.add_argument("task")
    amend.add_argument("-P", "--project", type=Path, required=True)
    amend.add_argument("--request", required=True)
    commands.add_parser("list", help="recover private run IDs")
    stats = commands.add_parser("stats", help="summarize verified private records by route")
    stats.add_argument("--mode", choices=("paper", "calibration"), default="paper")
    stats.add_argument("--prices", type=Path, help="CNY per million tokens, keyed by model")
    stats.add_argument("--csv", type=Path, help="create a new metrics-only CSV")
    stats.add_argument("--run-list", type=Path, help="read only these archived run IDs, one per line")
    stats.add_argument("--from-block", type=int, default=1, help="first assignment block, inclusive")
    stats.add_argument("--through-block", type=int, help="last assignment block, inclusive")
    args = parser.parse_args()
    if args.action == "run":
        result = start(args)
    elif args.action in ("list", "stats"):
        from geyserkey.report import history
        result = history(STATE, args)
    else:
        run = get(args.id)
        if args.action == "reconcile":
            from geyserkey.references import reconcile
            result = reconcile(run, args.task, args.project.resolve(), args.request)
        elif args.action == "status":
            result = {p: state(run, p) for p in ("generate", "verify")}
            if (run / "prepare.order").exists():
                result["prepare"] = state(run, "prepare")
                result["prepare"]["ready"] = (run / "prepare.ready").exists()
                result["prepare"]["closed"] = (run / "prepare.closed").exists()
            result["attempts"] = len(list((run / "attempts").glob("*.json")))
            result["directory"] = str(run)
        else:
            gen, allocation = checked(run, "generate")
            if args.action == "verify":
                require(SHA.fullmatch(args.reviewed) and gen["review"] == args.reviewed,
                        "Review digest mismatch")
                names = {r["id"] for r in gen["rows"] if "source" in r}
                require(set(args.exclude) < names, "Review at least one candidate and check excluded IDs")
                options = {}
                if args.project_build is not None:
                    require(SHA.fullmatch(args.project_build)
                            and read(run / "request.json")["mode"] == "paper", "Pin a paper build")
                    options["project_build"] = args.project_build
                result = submit(run, "verify", review=args.reviewed, generation=digest(gen),
                                exclude=sorted(set(args.exclude)), resume_at=args.resume_failed_at,
                                **options)
            elif args.action == "review":
                result = dict(review=gen["review"], directory=str(run / "candidates"),
                              rows=gen["rows"], slurm=allocation)
                if "prepare" in gen:
                    result["prepare"] = gen["prepare"]
            else:
                from geyserkey.report import finish
                if (args.action == "clean" and (run / "prepare.order").exists()
                        and not (run / "verify.order").exists()):
                    require(preparation(run, read(run / "request.json")) is None,
                            "Wait for the unused preparation to finish")
                result = finish(run, gen, allocation, checked, args.action == "clean")
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        if "_work" in sys.argv:
            # Restrict scheduler logs to categories and source locations.
            import traceback
            for frame in traceback.extract_tb(exc.__traceback__)[-6:]:
                print(Path(frame.filename).name, frame.lineno, frame.name)
            print(type(exc).__name__)
            sys.exit(1)
        sys.exit(str(exc) if isinstance(exc, ValueError) else type(exc).__name__)
