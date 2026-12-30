"""Read a group of independent CPU jobs in one accounting snapshot."""

import math
import re
import subprocess
import time

from .queue import RUN, digest, read, require


ACTIVE = {"PENDING", "CONFIGURING", "RUNNING", "COMPLETING"}


def reference(run, phase):
    jobfile = run / (phase + ".job")
    if not jobfile.exists():
        return {"state": "unconfirmed" if (run / (phase + ".order")).exists() else "absent"}
    job = read(jobfile)["job"]
    require(re.fullmatch("[0-9]+", job), "Invalid job number")
    return dict(job=job, state="unconfirmed")


def accounting(numbers):
    """Query distinct allocations only. Missing or ambiguous evidence stays unconfirmed."""
    ids = sorted(set(numbers))
    result = {}
    for start in range(0, len(ids), 128):
        group = ids[start:start + 128]
        output = subprocess.check_output(
            ["sacct", "-nXP", "-j", ",".join(group), "-o",
             "JobIDRaw,State,ExitCode,NodeList,ElapsedRaw,Partition,Account,AllocCPUS,JobName%45"],
            text=True, timeout=25)
        for line in output.splitlines():
            fields = line.split("|")
            job = fields[0]
            if job not in group:
                continue
            if job in result or len(fields) != 9 or not fields[4].isdigit() or not fields[7].isdigit():
                result[job] = dict(job=job, state="unconfirmed")
                continue
            _, status, code, node, elapsed, part, account, cpus, name = fields
            result[job] = dict(job=job, state=status, exit=code, node=node, seconds=int(elapsed),
                               cpus=int(cpus), partition=part, account=account, name=name)
    return result


def state(run, phase):
    ref = reference(run, phase)
    if "job" not in ref:
        return ref
    return accounting([ref["job"]]).get(ref["job"], ref)


def stages(run):
    refs = {p: reference(run, p) for p in ("generate", "verify")}
    if (run / "prepare.order").exists():
        refs["prepare"] = reference(run, "prepare")
    return refs


def snapshot(run, refs, jobs):
    # The same allocation can appear in both prepare and verify.
    result = {k: jobs.get(v.get("job"), v).copy() for k, v in refs.items()}
    if "prepare" in result:
        result["prepare"]["ready"] = (run / "prepare.ready").exists()
        result["prepare"]["closed"] = (run / "prepare.closed").exists()
    return result


def status(run):
    refs = stages(run)
    result = snapshot(run, refs, accounting(r["job"] for r in refs.values() if "job" in r))
    result["attempts"] = len(list((run / "attempts").glob("*.json")))
    result["directory"] = str(run)
    return result


def next_action(run, phases, check):
    if phases["generate"]["state"] in ACTIVE:
        return "waiting"
    gen, _ = check(run, "generate", phases["generate"])
    verify = phases["verify"]
    if verify["state"] in ACTIVE:
        return "waiting"
    if verify["state"] == "absent":
        if not any("source" in r for r in gen["rows"]):
            return "result"
        if phases.get("prepare", {}).get("state") == "unconfirmed":
            return "inspect"
        return "review"
    check(run, "verify", verify)
    require(read(run / "verify.order")["generation"] == digest(gen), "Different generation")
    return "result"


def queue(state_dir, metrics, names, get, check):
    """List actionable runs without writing records or reading candidate bodies."""
    if not names:
        # Skip archived runs by name before accessing individual run directories.
        archived = {p.stem for p in metrics.glob("*.json")}
        names = sorted(p.name for p in state_dir.glob("*")
                       if RUN.fullmatch(p.name) and p.name not in archived)
    require(len(names) == len(set(names)) and all(RUN.fullmatch(s) for s in names),
            "Expected distinct run IDs")
    groups = {key: [] for key in ("review", "result", "waiting", "inspect", "recorded")}
    pending = {}
    errors = (OSError, ValueError, KeyError, TypeError, AttributeError, OverflowError)
    for name in names:
        item = dict(run=name)
        try:
            run = get(name)
            request = read(run / "request.json")
            item.update(mode=request["mode"], issue=request["issue"])
            archive = metrics / (name + ".json")
            if archive.is_file():
                record = read(archive)
                require(record["run"] == name and digest(record) == digest(read(run / "record.json")),
                        "Archive mismatch")
                groups["recorded"].append(item)
            else:
                pending[run] = item, stages(run)
        except errors:
            groups["inspect"].append(item)
    jobs = accounting(r["job"] for _, refs in pending.values() for r in refs.values() if "job" in r)
    now = time.time()
    for run, (item, refs) in pending.items():
        phases = snapshot(run, refs, jobs)
        for kind, phase in phases.items():
            if phase["state"] != "absent":
                item[kind] = {k: v for k, v in phase.items() if k in ("job", "state", "exit", "ready", "closed")}
        try:
            action = next_action(run, phases, check)
            prep = phases.get("prepare", {})
            if action == "review" and prep.get("ready") and not prep["closed"] and prep["state"] == "RUNNING":
                info = read(run / "prepare.ready")
                item["idle_remaining_s"] = max(0, math.ceil(info["ready"] + info["idle_limit_s"] - now))
        except errors:
            action = "inspect"
        groups[action].append(item)
    groups["review"].sort(key=lambda item: item.get("idle_remaining_s", math.inf))
    return groups
