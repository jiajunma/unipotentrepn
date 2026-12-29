"""Recheck the pinned FormalGeyser intake on a CPU before making any calls."""

import asyncio
from pathlib import Path
from tempfile import TemporaryDirectory
from uuid import NAMESPACE_URL, uuid4, uuid5

import formal_geyser
from formal_geyser.coordination.api import ProjectOwner
from formal_geyser.coordination.config import initialize, load_config
from formal_geyser.coordination.hub import Hub
from formal_geyser.coordination.models import Actor, Command, ProjectConfig, Role, TaskContract
from formal_geyser.coordination.plugins import load_plugin

import preview

from .queue import identity, require


async def intake(batch, issues, project, revision, dispatch):
    fg = Path(formal_geyser.__file__).resolve().parent
    require(preview.git(fg, "rev-parse", "HEAD").strip() == preview.FG
            and not preview.git(fg, "status", "--porcelain", "--", "."), "formal_geyser_changed")
    preview.BASE = project / "tools/formal_geyser"
    with TemporaryDirectory(dir="/tmp", prefix="fgkey-intake-") as name:
        root = Path(name)
        receipt = dict(formal_geyser=preview.FG, project=revision, inputs={}, accepted_proofs=0)
        if batch["mode"] == "paper":
            n = batch["issue"]
            require(revision == batch["revision"], "paper_revision_changed")
            selection = preview.load_issues(revision, issues, (n,))[n]
            require(not selection["unmet"], "open_prerequisites")
            require(not selection.get("review_before_assignment"), "check_verified_items")
            require(all(t["item"] in selection["unchecked"] for t in batch["tasks"]),
                    "unchecked_item_required")
            plan = await preview.preview(root / "hub", root / "plan", revision, issues, (n,))
            require(n in plan["dependency_clear"] and not plan["accepted_proofs"]
                    and not plan["runs"] and not plan["workers"], "invalid_preview")
            receipt.update(issue=n, issue_snapshot=plan["issue_snapshot"],
                           updated_at=selection["updated_at"], parent=preview.uid(n))
        else:
            require(not issues, "unexpected_issues")
        # Publish the separately authorized translation jobs to a temporary
        # TaskHub. Do not mutate the issue preview, run its service or sign off.
        work = root / "tasks"
        # This hub coordinates external translation work. It does not
        # run a built-in model service or act as a Lean reviewer.
        model = dict(model="gpt-6.3-astra", effort="high")
        config = ProjectConfig(name="Guided Lean translations", domain="general",
                               requirements="gating", codex={**model, "home": str(root / "unused")},
                               integrator=model, reviewers=model, decisions=model, waker=model,
                               waits={"answer_deadline_minutes": 60})
        require(not config.repository.enabled and not config.sync.enabled, "unexpected_sync")
        initialize(work, config)
        with ProjectOwner(work):
            hub = Hub(work, config=load_config(work))
            try:
                for number, task in enumerate(batch["tasks"], start=1):
                    key = identity(task)
                    uid = str(uuid5(NAMESPACE_URL, "fgkey/" + key))
                    contract = TaskContract(
                        domain="general", acceptance_policy="general.peer@1", kind="work",
                        title=f"Translate {task['id']}", objective=task["statement"],
                        context=task["proof_by_gpt"],
                        constraints=["Return a proof term only. Refer any mathematical gap to GPT."],
                        priority=1,
                    )
                    load_plugin("general").validate_contract(contract)
                    command = Command(
                        name="task.publish", key=f"fgkey-{key}",
                        payload={"task_id": uid, "task_number": number,
                                 "contract": contract.model_dump(mode="json")},
                    )
                    result = await hub.execute(command, Actor(role=Role.OPERATOR))
                    require(result["id"] == uid and result["revision"] == 1, "invalid_contract")
                    receipt["inputs"][task["id"]] = uid
                require(len(await hub.list_tasks()) == len(batch["tasks"])
                        and not await hub.list_runs() and not await hub.list_workers(), "unexpected_run")

                async def command(name, payload=None, actor=Actor(role=Role.OPERATOR)):
                    return await hub.execute(Command(name=name, key=uuid4().hex,
                                                     payload=payload or {}), actor)

                run = await command("run.start")
                receipt.update(run=run["id"], claims={}, checkpoints=0)
                actors = {}
                try:
                    for name, uid in receipt["inputs"].items():
                        worker = await command("worker.register")
                        claim = await command("task.claim", dict(task_id=uid, revision=1,
                                              worker_id=worker["id"], run_id=run["id"]))
                        actors[name] = Actor(role=Role.WORKER, worker_id=worker["id"],
                                             attempt_id=claim["id"], fencing_token=claim["fencing_token"])
                        receipt["claims"][name] = {"worker": worker["id"], "attempt": claim["id"]}
                    rows = await asyncio.to_thread(dispatch, receipt)
                    require(len(rows) == len(actors) and {r["id"] for r in rows} == set(actors),
                            "dispatch_mismatch")
                    for row in rows:
                        checkpoint = dict(summary=f'{row["client"]} returned {row["status"]}.',
                                          next_action="Review the candidate and check it with Lean.")
                        await command("task.checkpoint", {"checkpoint": checkpoint}, actors[row["id"]])
                        receipt["checkpoints"] += 1
                finally:
                    await command("run.stop", {"run_id": run["id"]})
            finally:
                await hub.close()
        return receipt, rows


def admit(batch, issues, project, revision, dispatch):
    return asyncio.run(intake(batch, issues, project, revision, dispatch))
