"""Worker for reviewed batches. Both stages require a clean Slurm CPU allocation."""

import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

from . import clients
from .queue import (METRICS, assign, candidate, digest, prompt, proof_term, read, require, save, sha,
                    validate)


def translate(run, batch, task, assignment, request):
    started = time.time()
    client = assignment["client"]
    message = prompt(batch, task)
    row = dict(assignment, family=task["family"], prompt_sha256=sha(message.encode()),
               started=started, status="service_error", complete=False,
               translation_policy="elaboration-review-v2", timeout_s=request["timeout"])
    if "item" in task:
        row["item"] = task["item"]
    try:
        if client == "codex":
            result = clients.codex(message, run, task["id"], request["python"],
                                   request["group"], request["timeout"])
        else:
            result = clients.moonshot(client, message, request["timeout"])
        text = result.pop("answer", "")
        row.update(result)
        if row["complete"]:
            status, term = proof_term(text)
            row["status"] = status
            if term:
                unit, source = candidate(batch, task, term)
                row.update(unit=unit, source=sha(source.encode()))
                (run / "candidates" / (task["id"] + ".lean")).write_text(source)
    except Exception as exc:
        # Keep only categories. No arbitrary model messages or exception arguments.
        row["error"] = type(exc).__name__
    row["ended"] = time.time()
    row["wall_s"] = row["ended"] - started
    if "generation_s" in row:
        row["non_generation_s"] = row["wall_s"] - row["generation_s"]
    if row.get("error") == "timeout":
        row["status"] = "timeout"
    save(run / "attempts" / (task["id"] + ".json"), row)
    return row


def start_preparation(submit, run):
    try:
        return submit(run, "prepare")
    except Exception as exc:
        # Never repeat a submission with an unknown outcome or lose the generation.
        return {"error": type(exc).__name__}


def generate(run, request, batch, width, submit=None):
    from .intake import admit

    issues = (run / "issues.json").read_bytes() if request["issues"] else b""
    require(not issues or sha(issues) == request["issues"], "snapshot_changed")
    project = Path(request["project"])
    if batch["mode"] == "paper":
        # Both preview and verification use the pinned Git tree. A new
        # proof file committed to another wave cannot change that snapshot.
        tables = ["lean/blueprint/papers/" + name + ".tsv"
                  for name in ("work", "entries", "headings", "replays")]
        diff = subprocess.run(["git", "-C", str(project), "diff", "--quiet",
                               request["revision"], "HEAD", "--", *tables])
        require(diff.returncode == 0, "paper_index_changed")
    route = preparation = None

    def dispatch(admission):
        nonlocal route, preparation
        save(run / "admission.json", admission)
        (run / "attempts").mkdir(mode=0o700)
        (run / "candidates").mkdir(mode=0o700)
        rows = assign(METRICS, batch, run.name, request.get("retry"), request.get("handoff", False),
                      policy=request.get("policy"))
        save(run / "schedule.json", rows)
        route = "official_proxy" if any(r["client"] != "codex" for r in rows) else None
        # Site workers already have their own CPU allocations. Bound outstanding
        # site jobs independently so they never occupy the Moonshot API slots.
        count = request["concurrency"]
        with (ThreadPoolExecutor(max_workers=request["site_concurrency"]) as site,
              ThreadPoolExecutor(max_workers=count) as moonshot,
              ThreadPoolExecutor(max_workers=1) as builds):
            if request.get("overlap_build"):
                require(batch["mode"] == "paper" and submit is not None, "invalid_preparation")
                preparation = builds.submit(start_preparation, submit, run)
            pending = []
            for task, row in zip(batch["tasks"], rows, strict=True):
                pool = site if row["client"] == "codex" else moonshot
                pending.append(pool.submit(translate, run, batch, task, row, request))
            results = [f.result() for f in as_completed(pending)]
        results.sort(key=lambda row: row["id"])
        return results

    admission, results = admit(batch, issues, project, request["revision"], dispatch)
    save(run / "admission.json", admission)
    result = dict(admission=admission, route=route, rows=results,
                  review=digest({r["id"]: r["source"] for r in results if "source" in r}))
    if preparation is not None:
        result["prepare"] = preparation.result()
    return result


def work(run, phase, seal, submit):
    width = clients.allocation()
    started = time.time()
    job = os.environ["SLURM_JOB_ID"]
    request = read(run / "request.json")
    order = read(run / (phase + ".order"))
    require(digest(order) == seal and digest(request) == order["request"]
            and order["phase"] == phase and order["run"] == run.name, "request_changed")
    cpus = order["cpus"]
    require(width > 0 and int(os.environ["SLURM_CPUS_PER_TASK"]) == cpus,
            "allocation_changed")
    batch = read(run / "batch.json")
    require(digest(batch) == request["batch"], "batch_changed")
    validate(batch)
    if phase == "generate":
        result = generate(run, request, batch, width, submit)
    elif phase in ("prepare", "verify"):
        from .verify import verify

        order, result = verify(run, request, batch, width, order)
        phase, seal = order["phase"], digest(order)
    else:
        raise ValueError("invalid_phase")
    result.update(phase=phase, job=job, node=os.environ["SLURMD_NODENAME"], run=run.name,
                  submitted=order["submitted"],
                  cpus=width, started=started, ended=time.time(), seal=seal)
    save(run / (phase + ".json"), result)
    print(f"fgkey {run.name} {phase} {job} {digest(result)}", flush=True)
