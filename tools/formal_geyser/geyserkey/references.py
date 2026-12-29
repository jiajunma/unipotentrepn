"""Resolve omitted section parameters using a second, independently checked specification."""

import json
import re
import subprocess
from pathlib import Path

from .queue import METRICS, digest, locked, read, require, save, sha, targets


def explicit_reference(source):
    # Defs omit unused section variables, whereas theorems may retain
    # instances. Only make the given variables explicit on the reference.
    lines = source.split("def expected ", 1)[0].splitlines()
    binders = " ".join(line[len("variable "):] for line in lines if line.startswith("variable "))
    require(binders and source.count("def expected ") == 1, "Expected section variables")
    return source.replace("def expected ", "def expected " + binders + " ", 1)


def reconcile(run, task_id, project, request_id):
    """Keep the initial rejection immutable, including the original replay."""
    require(re.fullmatch("[0-9a-f]{32}", request_id), "Expected a lean4hpc request")
    original = read(METRICS / (run.name + ".json"))
    row = next((r for r in original["rows"] if r["id"] == task_id), None)
    require(row and row["status"] == "rejected" and row["target_matches"] is False
            and row["compile_exit"] == 0, "Only a failed reference comparison may be reviewed")
    old = (run / "candidates" / (row["id"] + ".lean")).read_bytes()
    require(sha(old) == row["source"], "Changed candidate")
    unit = row["unit"]
    path = project / "FgTrial" / (unit + ".lean")
    corrected = explicit_reference(old.decode()).encode()
    require(path.read_bytes() == corrected and not path.is_symlink(), "Only expose section parameters")
    answer = subprocess.check_output(
        [str(Path.home() / ".local/bin/lean4hpc"), "-P", str(project), "result", request_id, "--fresh"],
        timeout=60)
    audit = json.loads(answer)
    require(audit["status"] == "passed" and audit["request"] == request_id
            and audit["slurm"]["complete"] and audit["node_local"] and not audit["source_changes"]
            and path.read_bytes() == corrected, "Missing independent verification")
    spec, expected = targets(unit)
    proofs = {v["target"]["theorem"]: v for v in audit["inspections"]}
    spec_check, theorem = proofs[spec["theorem"]], proofs[expected["theorem"]]
    a, b = spec_check["evidence"], theorem["evidence"]
    require(spec_check["target"] == spec and theorem["target"] == expected and a["ok"] and b["ok"]
            and a["statement_returns_prop"] and b["target_matches"] and b["kind"] == "theorem"
            and a["kind"] == "definition" and b["module"] == a["module"] == expected["module"]
            and b["statement_module"] == a["module"] and not (set(a["axioms"] + b["axioms"])
            - {"propext", "Classical.choice", "Quot.sound"}), "Different target")
    replay = next(v for v in audit["replay"] if v["module"] == b["module"])
    require(replay["cache_hit"] is False, "Replay must be fresh")
    review = dict(run=run.name, id=row["id"], key=row["key"], original=digest(original),
                  source=row["source"], amended=sha(corrected), request=request_id,
                  job=audit["job"], target_matches=True, type_sha256=b["type_sha256"],
                  replay_s=replay["seconds"], axioms=b["axioms"], reason="omitted_section_parameters")
    with locked(METRICS):
        folder = METRICS / "reference-checks"
        folder.mkdir(mode=0o700, exist_ok=True)
        receipt = folder / (row["key"] + ".json")
        require(not receipt.exists() or read(receipt) == review, "Already checked")
        save(receipt, review)
    return review


def effective(record, row):
    if row["status"] == "rejected":
        link = METRICS / "reference-checks" / (row["key"] + ".json")
        if link.exists():
            note = read(link)
            require(note["original"] == digest(record) and note["run"] == row["run"]
                    and note["source"] == row["source"] and note["id"] == row["id"]
                    and note["key"] == row["key"] and note["target_matches"] is True,
                    "Mismatched reference check")
            return dict(row, status="verified", raw_status=row["status"],
                        reference_request=note["request"], target_matches=True,
                        type_sha256=note["type_sha256"], reference_replay_s=note["replay_s"])
    return dict(row, raw_status=row["status"])
