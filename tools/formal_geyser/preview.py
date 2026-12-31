"""Offline BMSZ issue intake for the unmodified FormalGeyser 7412b42 Python API.

Read a saved issue snapshot and the associated paper index. Publish only task drafts
to a fresh temporary TaskHub, exercise its dependency checks and export the plan.
No server, Codex, Lake, Git remote, readiness receipt or run is created.
"""

from __future__ import annotations

import argparse
import asyncio
import csv
import hashlib
import io
import json
import re
import subprocess
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory
from uuid import NAMESPACE_URL, uuid5

import formal_geyser
from formal_geyser.bootstrap_runtime import NOT_READY, require_ready
from formal_geyser.coordination.api import ProjectOwner
from formal_geyser.coordination.config import initialize, load_config
from formal_geyser.coordination.errors import HubError
from formal_geyser.coordination.hub import Hub
from formal_geyser.coordination.models import (
    Actor,
    Command,
    ProjectConfig,
    Role,
    TaskContract,
)
from formal_geyser.coordination.plugins import load_plugin

BASE = Path(__file__).resolve().parent
SNAPSHOT = BASE / "snapshot"
REPO = "https://github.com/jiajunma/unipotentrepn"
PROJECT = "3a0de85a90559114f15b24c82723480780896858"
FG = "7412b4228fb97f7d10999597afcf2239a42e6003"


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], encoding="utf8")


def table(revision, name):
    text = git(BASE, "show", f"{revision}:lean/blueprint/papers/{name}.tsv")
    return list(csv.DictReader(io.StringIO(text), delimiter="\t"))


def save(path, data):
    with path.open("x", encoding="utf8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
        f.write("\n")


def uid(number):
    link = f"{REPO}/issues/{number}" if number else f"{REPO}/issues#coordination"
    return str(uuid5(NAMESPACE_URL, link))


def paper_checklist(n, body, work, prereqs, items, pages):
    mentions = re.findall(r"^.*Prerequisites include ([#0-9, ]+)\.", body, re.MULTILINE)
    check(
        [int(x) for x in re.findall(r"#(\d+)", " ".join(mentions))] == prereqs,
        f"Prerequisite mismatch #{n}",
    )
    check(body.startswith(work["acceptance"]), f"Objective differs for #{n}")
    lines = re.findall(r"^- \[([xX ])\] \[([^,]+), p\. (\d+)\]", body, re.MULTILINE)
    check(
        len(lines) == len(re.findall(r"^- \[[xX ]\]", body, re.MULTILINE)),
        f"Unsupported checkbox #{n}",
    )
    check(
        [(k, p) for _, k, p in lines] == [(e["id"], pages[e["id"]]) for e in items],
        f"Paper checklist order, IDs or pages differ for #{n}",
    )
    return [k for mark, k, _ in lines if mark == " "]


def external_checklist(n, body, prereqs, declarations):
    """Check each statement link independently of the paper numbering."""
    before, heading, completion = body.partition("### Completion")
    _, label, section = before.partition("### Lean statement")
    check(heading and label, f"Missing external issue sections #{n}")
    section = section.split("\n### ", 1)[0]
    links = re.findall(
        r"\[`(BMSZ\.[\w.]+)`\]\("
        + re.escape(REPO)
        + r"/blob/main/lean/(CombUnipotent/[\w/]+)\.lean\)",
        section,
    )
    check(links and len(links) == section.count("[`BMSZ."), f"Invalid Lean statement links #{n}")
    names = [name for name, _ in links]
    check(len(set(names)) == len(names), f"Repeated statement link #{n}")
    for name, path in links:
        check(
            (name, path.replace("/", ".")) in declarations,
            f"Unrecognized statement or module #{n} for {name}",
        )
    # Parent issues and applications also appear in prose. Only work.tsv defines edges.
    references = {int(k) for k in re.findall(r"#(\d+)", body)}
    check(set(prereqs) <= references, f"Missing external prerequisite #{n}")
    steps = re.findall(r"^- \[([xX ])\] (.+)$", completion, re.MULTILINE)
    check(
        len(steps) == len(re.findall(r"^- \[[xX ]\]", body, re.MULTILINE)),
        f"Unsupported completion checklist #{n}",
    )
    return ",".join(names), [step for mark, step in steps if mark == " "]


def prerequisite_numbers(row, work_ids):
    if row["prerequisites"] == "-":
        return []
    return [work_ids[k] for k in row["prerequisites"].split(",")]


def dependency_scope(focus, rows, work_ids, issues):
    """Follow every open prerequisite and keep closed references for review."""
    if not focus:
        return set(issues)
    by_number = {int(w["issue"]): w for w in rows}
    for n in focus:
        check(n in issues, f"Unindexed focus issue #{n}")
        check(issues[n]["state"] == "open", f"Focus issue #{n} is closed")
    pending = list(focus)
    selected = set()
    while pending:
        n = pending.pop()
        if n in selected:
            continue
        selected.add(n)
        if issues[n]["state"] == "open":
            pending.extend(prerequisite_numbers(by_number[n], work_ids))
    return selected


def load_issues(revision, issue_bytes, focus=()):
    raw = json.loads(issue_bytes)
    issues = {i["issue_number"]: i for i in raw}
    rows = table(revision, "work")
    entries = table(revision, "entries")
    headings = table(revision, "headings")
    pages = {e["id"]: e["page"] for e in headings}
    work_ids = {w["work"]: int(w["issue"]) for w in rows}
    check(len(work_ids) == len(rows) == len(issues) == len(raw), "Duplicate or unindexed issue")
    check(all(type(n) is int and n > 0 for n in issues), "Invalid issue number")
    check(set(work_ids.values()) == set(issues), "Issue set and work.tsv differ")
    check(
        len(headings) == len(pages) == len(entries) == len({e["id"] for e in entries}),
        "Repeated entry",
    )
    check(set(pages) == {e["id"] for e in entries}, "Page and concordance IDs differ")
    check({e["work"] for e in entries} <= set(work_ids) | {"-"}, "Unknown work item")
    selected = dependency_scope(focus, rows, work_ids, issues)
    result = {}
    declarations = None
    for w in rows:
        n = work_ids[w["work"]]
        if n not in selected:
            continue
        i = issues[n]
        check(i["display_url"] == f"{REPO}/issues/{n}", f"Wrong issue URL for {n}")
        check(i["title"] == f"[{w['priority']}] {w['title']}", f"Title mismatch #{n}")
        check(
            i["state"] == "open" or (i["state"], i["state_reason"]) == ("closed", "completed"),
            f"Manual review needed for closed issue #{n}",
        )
        if i["state"] == "closed":
            continue
        prereqs = prerequisite_numbers(w, work_ids)
        items = [e for e in entries if e["work"] == w["work"]]
        statement = None
        if items:
            pending = paper_checklist(n, i["body"], w, prereqs, items, pages)
        else:
            if declarations is None:
                declarations = {
                    (r["declaration"], r["module"])
                    for r in table(revision, "replays")
                    if r["kind"] in {"definition", "inductive"}
                }
            statement, pending = external_checklist(n, i["body"], prereqs, declarations)
        check(pending, f"No unchecked statement in #{n}. Review scope manually.")
        result[n] = {
            "issue": n,
            "work": w["work"],
            "priority": w["priority"],
            "title": w["title"],
            "link": i["display_url"],
            "updated_at": i["updated_at"],
            "objective": w["acceptance"],
            "unmet": [b for b in prereqs if issues[b]["state"] == "open"],
            "closed_references": [b for b in prereqs if issues[b]["state"] == "closed"],
            "unchecked": pending,
            "entries": items,
            "body": i["body"],
        }
        if statement:
            result[n]["external_statement"] = statement
        # GitHub can lag behind a merged proof while its kernel replay is pending.
        proved = [e["id"] for e in items if e["id"] in pending and e["state"] in {"P", "E"}]
        if proved:
            result[n]["review_before_assignment"] = proved
    return result


def command(revision, n, info=None):
    constraints = [
        "Offline planning draft only. Do not start workers, edit the source tree or contact GitHub.",
        "Use the published JAMS article and Counting v4 with the project corrections. Preserve all hypotheses.",
        "A conditional deduction, a declaration, a model input and a verified proof have different scopes.",
        "Check the explicit mathematical inputs, the blueprint and the paper index. Keep each issue open until all claims are covered.",
    ]
    if n:
        base = f"{REPO}/blob/{revision}/lean/blueprint/papers"
        context = (
            f"Source {info['link']} at {info['updated_at']}. Project snapshot {revision}.\n"
            f"Paper index {base}/entries.tsv and verification ledger {base}/VERIFICATION.md.\n"
            "Closed prerequisites are GitHub references only. Recheck their scope before relying on them.\n\n"
            + info["body"].replace(f"{REPO}/blob/main/", f"{REPO}/blob/{revision}/")
        )
        title = f"[{info['priority']}] #{n} {info['title']}"
        if "external_statement" in info:
            constraints.append(
                f"Review the Lean declarations {info['external_statement']}. "
                "Checking a definition or structure leaves the proof obligation open."
            )
        if review := info.get("review_before_assignment"):
            constraints.append(
                f"The concordance records proofs for unchecked items {', '.join(review)}. "
                "Check the ledger and any pending replay before assigning work."
            )
        objective = info["objective"]
        reqs = [{"key": f"issue-{p}", "task_id": uid(p), "task_revision": 1} for p in info["unmet"]]
        priority = int(info["priority"][1:])
    else:
        title = "Review the BMSZ issue plan"
        context = f"{REPO}/tree/{revision}/lean/blueprint/papers"
        objective = (
            "Reconcile open issue scope with the concordance and current evidence. "
            "This coordination draft grants no proof acceptance or publication authority."
        )
        reqs, priority = [], 3
    contract = TaskContract(
        domain="lean",
        acceptance_policy="lean.peer@1",
        kind="work",
        title=title,
        objective=objective,
        context=context,
        requirements=reqs,
        constraints=constraints,
        priority=priority,
    )
    load_plugin("lean").validate_contract(contract)
    return Command(
        name="task.publish",
        key=f"bmsz-{n}-{revision}",
        payload={"task_id": uid(n), "task_number": n, "contract": contract.model_dump(mode="json")},
    )


async def preview(workspace, out, revision, issue_bytes, focus=()):
    issues = load_issues(revision, issue_bytes, focus)
    depends = {n: i["unmet"] for n, i in issues.items()}
    order = list(TopologicalSorter(depends).static_order())
    items = [command(revision, 0)] + [command(revision, n, issues[n]) for n in order]
    config = ProjectConfig(
        name="BMSZ dependency preview",
        domain="lean",
        requirements="gating",
        codex={"home": str(workspace / "unused-home")},
    )
    check(not config.repository.enabled and not config.sync.enabled, "Unexpected Git configuration")
    initialize(workspace, config)
    actor = Actor(role=Role.OPERATOR)
    with ProjectOwner(workspace):
        hub = Hub(workspace, config=load_config(workspace))
        try:
            for item in items:
                result = await hub.execute(item, actor)
                check(
                    result["id"] == item.payload["task_id"] and result["revision"] == 1,
                    "Unexpected identity",
                )
            for item in items:
                repeated = await hub.execute(item, actor)
                check(repeated["id"] == item.payload["task_id"], "Idempotency failure")
            tasks = await hub.list_tasks()
            check(
                len(tasks) == len(items) and {t["task_number"] for t in tasks} == {0, *issues},
                "Task list differs from the open issues and coordination task",
            )
            for t in tasks:
                check(t["id"] == uid(t["task_number"]), "Issue to task mismatch")
                check(not t["artifacts"] and not t["active_attempts"], "Unexpected execution")
            graph = await hub.task_graph(include_met=True)
            edges = {(link["source"], link["target"]) for link in graph["links"]}
            expected = {(uid(pre), uid(n)) for n in issues for pre in depends[n]}
            check(
                edges == expected and len(edges) == len(graph["links"]) and not graph["deadlocks"],
                "Unexpected dependency graph",
            )
            # TaskHub displays only endpoints of links, omitting independent tasks.
            endpoints = {node for pair in expected for node in pair}
            check(
                len(graph["tasks"]) == len(endpoints)
                and {t["id"] for t in graph["tasks"]} == endpoints,
                "Dependency graph nodes differ from the expected endpoints",
            )
            check(not any(link["met"] for link in graph["links"]), "Unexpected evidence")
            check(
                not (await hub.list_workers()) and not (await hub.list_runs()),
                "Unexpected worker or run",
            )

            def inspect(c):
                gates = {}
                for task in tasks:
                    n = task["task_number"]
                    if not n:
                        continue
                    try:
                        hub._valid_inputs(c, task["contract"])
                    except HubError as e:
                        if e.code != "PREREQUISITES_MISSING":
                            raise
                        gates[n] = e.code
                    else:
                        gates[n] = "DEPENDENCIES_CLEAR"
                    check(
                        bool(depends[n]) == (gates[n] == "PREREQUISITES_MISSING"),
                        f"Gate mismatch #{n}",
                    )
                try:
                    require_ready(hub, c)
                except HubError as e:
                    check(e.code == NOT_READY, "Unexpected refusal")
                    return gates, e.code
                raise RuntimeError("Preview must not have a prepared Lean environment")

            gates, blocked = await hub.db.read(inspect)
        finally:
            await hub.close()
    out.mkdir(mode=0o700, exist_ok=False)
    (out / "contracts").mkdir()
    for item in items:
        number = item.payload["task_number"]
        save(out / "contracts" / f"{number:02}.json", item.model_dump(mode="json"))
    save(out / "task-graph.json", graph)
    assigned = {n: {k: v for k, v in i.items() if k != "body"} for n, i in sorted(issues.items())}
    summary = {
        "project": revision,
        "formal_geyser": FG,
        "mode": "offline draft",
        "domain": config.domain,
        "policy": "lean.peer@1",
        "issue_snapshot": hashlib.sha256(issue_bytes).hexdigest(),
        "open": len(issues),
        "unchecked": sum(len(i["unchecked"]) for i in issues.values()),
        "root_drafts": 1,
        "task_count": len(tasks),
        "repeated_keys": len(items),
        "requirements": len(edges),
        "dependency_cycles": graph["deadlocks"],
        "dependency_clear": sorted(n for n, g in gates.items() if g == "DEPENDENCIES_CLEAR"),
        "waiting": sorted(n for n, g in gates.items() if g == "PREREQUISITES_MISSING"),
        "environment": blocked,
        "runs": 0,
        "workers": 0,
        "accepted_proofs": 0,
    }
    if focus:
        summary["focus"] = sorted(set(focus))
        summary["scoped_issues"] = sorted(set(issues).union(
            n for i in issues.values() for n in i["closed_references"]
        ))
    review = {
        n: i["review_before_assignment"]
        for n, i in issues.items()
        if "review_before_assignment" in i
    }
    external = [i for i in issues.values() if "external_statement" in i]
    if external:
        summary["external_issues"] = sorted(i["issue"] for i in external)
        summary["external_unchecked"] = sum(len(i["unchecked"]) for i in external)
    if review:
        summary["review_before_assignment"] = review
    save(out / "summary.json", summary)
    save(out / "issues-by-number.json", assigned)
    with (out / "dependencies.tsv").open("x", newline="", encoding="utf8") as f:
        write = csv.writer(f, delimiter="\t", lineterminator="\n").writerow
        write(
            [
                "issue",
                "work",
                "priority",
                "open_prerequisites",
                "closed_references",
                "dependency_check",
                "unchecked_count",
                "unchecked_ids",
                "title",
                "link",
            ]
        )
        for n, i in assigned.items():
            write(
                [
                    n,
                    i["work"],
                    i["priority"],
                    ",".join(map(str, i["unmet"])),
                    ",".join(map(str, i["closed_references"])),
                    gates[n],
                    len(i["unchecked"]),
                    i.get("external_statement") or ",".join(i["unchecked"]),
                    i["title"],
                    i["link"],
                ]
            )
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="New directory for exported task drafts")
    parser.add_argument("--issues", type=Path, help="JSON snapshot of the indexed GitHub issues")
    parser.add_argument("--revision", help="Matching unipotentrepn commit or ref")
    parser.add_argument(
        "--focus", type=int, action="append", default=[],
        help="An open issue and its prerequisites. Repeat to combine scopes.",
    )
    args = parser.parse_args()
    if (args.issues is None) != (args.revision is None):
        parser.error("Supply --issues and --revision together.")
    if args.focus and args.issues is None:
        parser.error("A focused preview requires --issues and --revision.")
    if args.output.exists():
        parser.error("Use a new output directory.")
    # The preview calls internal TaskHub checks. Require the reviewed editable checkout.
    fg_path = Path(formal_geyser.__file__).resolve().parent
    check(git(fg_path, "rev-parse", "HEAD").strip() == FG, f"Expected FormalGeyser {FG}")
    check(not git(fg_path, "status", "--porcelain", "--", "."), "FormalGeyser sources have changed")
    ref = args.revision or PROJECT
    revision = git(BASE, "rev-parse", "--verify", "--end-of-options", ref + "^{commit}").strip()
    issues = (args.issues or SNAPSHOT / "issues.json").read_bytes()
    with TemporaryDirectory(prefix="bmsz-taskhub-") as d:
        summary = asyncio.run(preview(Path(d) / "drafts", args.output, revision, issues, args.focus))
    if args.issues is None:
        expected = {}
        for row in (SNAPSHOT / "SHA256SUMS").read_text(encoding="utf8").splitlines():
            digest, name = row.split("  ", 1)
            expected[Path(name)] = digest
        actual = {
            file.relative_to(args.output): hashlib.sha256(file.read_bytes()).hexdigest()
            for file in args.output.rglob("*")
            if file.is_file()
        }
        check(set(expected) == set(actual), "Unexpected plan file list")
        for name, digest in expected.items():
            check(actual[name] == digest, f"Reference differs for {name}")
            example = SNAPSHOT / name.name
            if example.is_file():
                check(
                    hashlib.sha256(example.read_bytes()).hexdigest() == digest,
                    f"Stale example {name}",
                )
    print(json.dumps(summary, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
