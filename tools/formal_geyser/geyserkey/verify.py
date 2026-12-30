"""Check reviewed proof terms in a disposable Lake project with lean4hpc's backend."""

import os
from pathlib import Path
import subprocess
import sys
import re
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

from . import overlap
from .clients import SENSITIVE
from .queue import SHA, digest, locked, read, require, save, sha, targets

HPC = Path.home() / ".local/bin/lean4hpc"
IMPORT_SLOTS = 4


def import_slot(prefix, key):
    """Route interleaved issues to a bounded collection of dependency archives.

    This is only a scheduling hint. BuildCache checks its own inputs, archive
    and checksum under its own lock, even if a slot changed while we built.
    """
    require(SHA.fullmatch(key), "invalid_dependency_key")
    prefix.mkdir(mode=0o700, exist_ok=True)
    require(not prefix.is_symlink(), "invalid_import_root")
    with locked(prefix):
        path = prefix / "slots.json"
        if path.exists():
            entries = read(path)
            require(isinstance(entries, list) and len(entries) <= IMPORT_SLOTS
                    and all(isinstance(e, list) and len(e) == 2
                            and isinstance(e[0], str) and SHA.fullmatch(e[0])
                            and type(e[1]) is int for e in entries)
                    and {e[1] for e in entries} == set(range(len(entries)))
                    and len({e[0] for e in entries}) == len(entries), "invalid_import_slots")
            slots = dict(entries)
        else:
            slots = {}
            # Slot zero is compatible with the previous single-archive layout.
            index = prefix / "build-cache/index.json"
            if index.is_file():
                old = read(index).get("key")
                if isinstance(old, str) and SHA.fullmatch(old):
                    slots[old] = 0
        # Keep physical slots stable when updating recency.
        if key in slots:
            number = slots.pop(key)
        elif len(slots) == IMPORT_SLOTS:
            number = slots.pop(next(iter(slots)))
        else:
            number = len(slots)
        slots[key] = number
        state = prefix if number == 0 else prefix / ("slot-" + str(number))
        state.mkdir(mode=0o700, exist_ok=True)
        require(not state.is_symlink(), "invalid_import_slot")
        directory = state / "build-cache"
        directory.mkdir(mode=0o700, exist_ok=True)
        require(not directory.is_symlink(), "invalid_import_directory")
        save(path, list(slots.items()))
        return state, number


def project_files(root, batch, request):
    """Take the conventional project layout from the approved Git tree, never a dirty Lake tree."""
    import staging

    project = root / "lean"
    project.mkdir(parents=True)
    external = any(m.split(".")[0] not in ("Init", "Std", "Lean") for m in batch["imports"])
    paths = ["lean-toolchain"] + (["lakefile.toml", "lake-manifest.json"] if external else [])
    pending = set(batch["imports"])
    seen = set()
    # Inspect only the transitive imports. Streaming the whole monorepo on
    # every compute node is particularly expensive on a shared filesystem.
    with subprocess.Popen(["git", "-C", request["project"], "cat-file", "--batch"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as git:
        def materialize(relative):
            git.stdin.write(f'{request["revision"]}:lean/{relative}\n'.encode())
            git.stdin.flush()
            header = git.stdout.readline()
            m = re.fullmatch(rb"[0-9a-f]+ blob (\d+)\n", header)
            require(m, "missing_git_blob")
            size = int(m[1])
            data = git.stdout.read(size)
            require(len(data) == size and git.stdout.read(1) == b"\n", "short_git_blob")
            dest = project / relative
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            return data

        for path in paths:
            materialize(path)
        while pending:
            module = pending.pop()
            if module in seen or module.split(".")[0] != "CombUnipotent":
                continue
            require(staging.VALID.fullmatch(module), "invalid_import")
            seen.add(module)
            data = materialize(module.replace(".", "/") + ".lean")
            for line in staging.lines(data.decode("utf-8-sig")):
                if not line or line in ("module", "prelude"):
                    continue
                match = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w'.]+)", line)
                if not match:
                    require(not re.search(r"\bimport\b", line), "unsupported_import")
                    break
                pending.add(match[1])
        git.stdin.close()
        require(git.wait() == 0, "git_read_failed")
    lakefile = project / "lakefile.toml"
    with lakefile.open("a") as stream:
        if not external:
            stream.write('name = "GeyserTrials"\n')
        stream.write('\n[[lean_lib]]\nname = "FgTrial"\nallowNonModules = true\n')
    units = project / "FgTrial"
    units.mkdir()
    (units / "Base.lean").write_text("".join(f"import {name}\n" for name in batch["imports"]))
    return project


def compile_one(work, search, row, run, limit):
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=search, OMP_NUM_THREADS="1")
    path = "FgTrial/" + row["unit"] + ".lean"
    started = time.time()
    try:
        p = subprocess.run(["lean", "-j1", path], cwd=work, env=env, capture_output=True,
                           text=True, errors="replace", timeout=limit)
        text = p.stdout + p.stderr
        row["compile_exit"] = p.returncode
        if p.returncode != 0:
            row["status"] = "lean_error" if p.returncode == 1 and "error" in text else "check_error"
            if not SENSITIVE.search(text):
                (run / "diagnostics" / (row["id"] + ".txt")).write_text(text[:6000])
        else:
            row["status"] = "compiled"
    except subprocess.TimeoutExpired:
        row["status"] = "timeout"
    row["check_started"] = started
    row["check_s"] = time.time() - started


def verified_rows(rows, report):
    """No successful source check alone counts as a verified proof."""
    import backend

    fresh = {r["module"]: r for r in report["replay"] if r["cache_hit"] is False}
    inspections = {i["target"]["theorem"]: i["evidence"] for i in report["inspections"]}
    for row in rows:
        if row["status"] != "compiled":
            continue
        unit = row["unit"]
        spec, goal = targets(unit)
        a, b = inspections[spec["theorem"]], inspections[goal["theorem"]]
        module = goal["module"]
        require(module in fresh and a["module"] == b["module"] == b["statement_module"] == module,
                "missing_fresh_evidence")
        row.update(replay_s=fresh[module]["seconds"], axioms=b["axioms"],
                   target_matches=b["target_matches"], type_sha256=b["type_sha256"])
        valid = (a["ok"] and b["ok"] and a["kind"] == "definition" and a["statement_returns_prop"]
                 and b["kind"] == "theorem" and b["target_matches"] and
                 not (set(a["axioms"] + b["axioms"]) - backend.ALLOWED))
        row["status"] = "verified" if valid else "rejected"


def project_build(config, registered, checksum):
    """Allow only the pinned project's own seed and a matching environment."""
    seed = registered.get("build")
    require(registered["env"] == config["env"] and seed and SHA.fullmatch(checksum)
            and seed["sha256"] == checksum, "Unregistered project build or environment mismatch")
    return dict(config, build=seed)


def reviewed_files(run, order, project):
    """Only a sealed verification order may introduce generated source."""
    generated = read(run / "generate.json")
    require(order["phase"] == "verify" and order["generation"] == digest(generated),
            "generation_changed")
    if "prepare" in order:
        require(generated["prepare"] == {"job": os.environ["SLURM_JOB_ID"], "seal": order["prepare"]},
                "wrong_preparation")
    rows = generated["rows"]
    hashes = {r["id"]: r["source"] for r in rows if "source" in r}
    require(order["review"] == digest(hashes) and set(order["exclude"]) < set(hashes),
            "invalid_review")
    include = []
    (run / "diagnostics").mkdir(mode=0o700)
    for row in rows:
        if row["id"] in order["exclude"]:
            row["status"] = "excluded"
        elif row["id"] in hashes:
            path = run / "candidates" / (row["id"] + ".lean")
            data = path.read_bytes()
            require(not path.is_symlink() and sha(data) == hashes[row["id"]], "candidate_changed")
            (project / "FgTrial" / (row["unit"] + ".lean")).write_bytes(data)
            include.append(row)
    return rows, include


def inputs(project, include):
    import staging

    modules = [{"module": "FgTrial.Base"}] + [targets(r["unit"])[0] for r in include]
    return staging.source_files(project, modules)


def verify(run, request, batch, width, order):
    sys.path.insert(0, str(HPC.resolve(strict=True).parent))
    import backend
    import staging

    early = order["phase"] == "prepare"
    require(not early or (request.get("overlap_build") and batch["mode"] == "paper"
                          and order.get("project_build") == request.get("project_build")),
            "invalid_preparation")
    os.environ.update(LEAN_NUM_THREADS=str(width), OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    before = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="fgkey-check-", dir="/tmp") as name:
        root = Path(name)
        revision = order.get("verify_revision", request["revision"])
        project = project_files(root / "inputs", batch, dict(request, revision=revision))
        state = root / "state"
        state.mkdir()
        config = staging.profile(project)
        if "project_build" in order:
            original = staging.profile(Path(request["project"]) / "lean")
            config = project_build(config, original, order["project_build"])
        staging.preflight(project, config)
        save(state / "profile.json", config)
        include = []
        if not early:
            rows, include = reviewed_files(run, order, project)
        files = inputs(project, include)
        source = staging.materialize(state, files)
        stage = staging.LocalStage(state, root / "local")
        work, cache = stage(source)
        seed = config["build"]
        if seed and len(list(source.rglob("*.lean"))) < seed.get("min_modules", 1):
            seed = None
        require(staging.same(work, files), "staged_sources_changed")
        staged = time.monotonic()
        # One Lake writer. The quick checks below are single-threaded, read only
        # the prepared import closure, and emit no object files.
        dep_cache = None
        if any(m.startswith("CombUnipotent.") for m in batch["imports"]):
            # The bounded dependency delta is separate from every task. The
            # candidate files, helper verdicts and replay markers are excluded.
            from build_cache import BuildCache, dependency_key
            dep_files = staging.source_files(work, [{"module": "FgTrial.Base"}])
            if len(dep_files) >= 16:
                compiler = backend.run(["lean", "--version"], work)
                key, _ = dependency_key(dep_files, {"FgTrial.Base"}, config, compiler)
                prefix, slot = import_slot(run.parent / "imports", key)
                dep_cache = BuildCache(prefix, work, dep_files, {"FgTrial.Base"}, config, compiler)
                dep_cache.record["slot"] = slot
                dep_cache.prepare()
        backend.run(["lake", "build", "+FgTrial.Base:olean"], work)
        require(staging.same(work, files), "built_sources_changed")
        if dep_cache:
            dep_cache.publish()
        search = backend.run(["lake", "env", "printenv", "LEAN_PATH"], work)
        built = time.monotonic()
        timing = dict(stage=staged - before, dependencies=built - staged)
        if early:
            ready = time.time()
            approved = overlap.wait_for_review(run, order, os.environ["SLURM_JOB_ID"],
                                               request["minutes"] * 60 - (built - before))
            timing["wait_for_review"] = time.monotonic() - built
            if approved is None:
                return order, dict(unused=True, timing=timing, accepted_proofs=0)
            order = approved
            rows, include = reviewed_files(run, order, project)
            # Keep the sole Lake writer and its built imports. Only the approved
            # leaf modules may be added to this private tree after the handoff.
            all_files = inputs(project, include)
            leaves = {Path("FgTrial", r["unit"] + ".lean") for r in include}
            require(all_files.keys() - files.keys() == leaves
                    and all(all_files.get(p) == data for p, data in files.items()),
                    "changed_imports")
            for path in leaves:
                with (work / path).open("xb") as stream:
                    stream.write(all_files[path])
            files = all_files
            source = staging.materialize(state, files)
            require(staging.same(work, files), "staged_sources_changed")
        checking = time.monotonic()
        parallel = min(width, len(include))
        with ThreadPoolExecutor(max_workers=parallel) as pool:
            jobs = [pool.submit(compile_one, work, search, row, run, request["timeout"])
                    for row in include]
            for f in jobs:
                f.result()
        compiled = time.monotonic()
        selected = [target for r in include if r["status"] == "compiled" for target in targets(r["unit"])]
        checks = None
        if selected:
            checks = backend.check(work, selected, cache, width, fresh=True)
            checks["request"] = dict(targets=selected, fresh=True, crosscheck=False)
            require(not checks["ok"] or backend.passed(checks), "incomplete_audit")
            verified_rows(rows, checks)
        require(staging.same(work, files), "inputs_changed")
        if checks and stage.seeds:
            staging.publish_seed(*stage.seeds)
        timing.update(parallel_checks=compiled - checking, audit=time.monotonic() - compiled)
        result = dict(rows=rows, checks=checks, timing=timing, parallel=parallel, revision=revision,
                      project_build=seed["sha256"] if seed else None,
                      build_cache=dep_cache.record if dep_cache else None,
                      source=backend.snapshot(source), pin=config["pin"], accepted_proofs=0)
        if early:
            result.update(ready=ready, reviewed_at=order["reviewed_at"])
        return order, result
