"""Persistent single-owner reservations for guided formalization."""

import fcntl
import hashlib
import json
import os
import random
import re
import secrets
import tempfile
from contextlib import contextmanager
from pathlib import Path

from .clients import SENSITIVE

METRICS = Path.home() / ".local/share/formal-geyserkey/metrics/v1"

BLOCK = ("codex", "kimi", "codex-kimi")
NAME = re.compile(r"[a-zA-Z][a-zA-Z0-9_-]{0,63}")
MODULE = re.compile(r"[a-zA-Z][\w']*(?:\.[a-zA-Z][\w']*)*")
SHA = re.compile("[0-9a-f]{64}")
RUN = re.compile("[0-9a-f]{24}")
KIMI_TRANSLATIONS = 4
FIRST = "kimi-first-v1"
BALANCED = "four-translations-v1"


def translation(row):
    """No model answer means no opportunity for the translator to pass."""
    return row["status"] != "service_error" and not (
        row["status"] == "timeout" and not row.get("complete"))


def check_kimi_round(state, previous, handoff, policy):
    """Use the archived chain, including receipts from before this policy."""
    key, route = previous["key"], previous["client"]
    run, rounds = previous["run"], 0
    for attempt in range(previous["attempt"], 0, -1):
        require(isinstance(run, str) and RUN.fullmatch(run), "Missing retry predecessor")
        path = state / (run + ".json")
        require(path.is_file() and not path.is_symlink(), "Record result before a Kimi retry")
        record = read(path)
        found = [r for r in record["rows"] if r["key"] == key]
        require(record["run"] == run and len(found) == 1, "Invalid repair receipt")
        row = found[0]
        require(row["run"] == run and row["client"] == row["first_client"] == route
                and row["attempt"] == attempt and row["id"] == previous["id"]
                and row["status"] != "verified" and not row.get("handoff"),
                "Invalid Kimi retry chain")
        rounds += int(translation(row))
        run = row.get("previous")
    require(run is None, "Truncated retry chain")
    if policy == FIRST:
        require(handoff == (rounds >= 1),
                "Use a Codex handoff after one failed translation. Retry transport errors first")
    elif handoff:
        require(rounds >= KIMI_TRANSLATIONS, "Retry this Kimi route through translation four first")
    else:
        require(rounds < KIMI_TRANSLATIONS, "Four failed translations. Use a Codex handoff")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(obj):
    return sha(json.dumps(obj, sort_keys=True, ensure_ascii=False, allow_nan=False).encode())


def read(path):
    return json.loads(path.read_bytes())


def save(path, obj):
    with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False, encoding="utf8") as out:
        json.dump(obj, out, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False)
        out.write("\n")
    os.replace(out.name, path)


@contextmanager
def locked(directory):
    with (directory / "queue.lock").open("a") as stream:
        fcntl.flock(stream, fcntl.LOCK_EX)
        yield


def validate(batch):
    require(set(batch) <= {"mode", "issue", "revision", "imports", "setup", "tasks"},
            "Unexpected batch fields")
    mode = batch["mode"]
    require(mode in ("calibration", "paper"), "Choose calibration or paper")
    if mode == "paper":
        require(type(batch["issue"]) is int and batch["issue"] > 0
                and re.fullmatch("[0-9a-f]{40}", batch["revision"]), "Pin a paper issue and revision")
    else:
        require("issue" not in batch and "revision" not in batch, "Use paper mode for an issue")
    require(isinstance(batch["imports"], list) and 1 <= len(batch["imports"]) <= 32
            and all(MODULE.fullmatch(m) for m in batch["imports"]), "Invalid imports")
    require(isinstance(batch.get("setup", ""), str), "Expected Lean setup text")
    require(isinstance(batch["tasks"], list) and 1 <= len(batch["tasks"]) <= 128, "Check batch size")
    ids, keys = set(), set()
    for task in batch["tasks"]:
        require(set(task) <= {"id", "family", "item", "proof_by_gpt", "statement", "context", "binders"}
                and all(isinstance(v, str) and v.strip() for v in task.values()),
                "Only reviewed text fields are accepted")
        require(NAME.fullmatch(task["id"]) and NAME.fullmatch(task["family"]),
                "Invalid task name or family")
        require(task.get("statement") and task.get("proof_by_gpt"), "A GPT proof and a goal are required")
        require((mode == "paper") == ("item" in task), "Name an unchecked item for every paper goal")
        key = identity(task)
        require(task["id"] not in ids and key not in keys, "Repeated task or proposition")
        require(len(prompt(batch, task).encode()) <= 60000, "Task too large")
        ids.add(task["id"])
        keys.add(key)
    require(not SENSITIVE.search(json.dumps(batch, ensure_ascii=False)), "Potential secret in task")


def identity(task):
    # A different proof, path, revision or task alias must not reassign the same goal.
    return sha("".join((task.get("binders", "") + task["statement"]).split()).encode())


def prompt(batch, task):
    lines = "\n".join("import " + name for name in batch["imports"])
    binders = task.get("binders", "")
    return (
        "Translate the complete GPT proof below to Lean 4. Return only a proof term starting "
        "with by, suitable after := . No theorem header, tools, markdown, prose, sorry, admit, "
        "axioms, new definitions, commands or metaprogramming. Do not solve missing mathematics. "
        "If the proof is insufficient return exactly NEEDS_GPT. "
        "Before returning, carefully check the Lean elaboration of each line, including implicit "
        "arguments, types and coercions, rewrite orientation, tactic side goals, and the exact "
        "signatures in the context. Return only the checked term or NEEDS_GPT.\n"
        f"Environment\n{lines}\n{batch.get('setup', '')}\n"
        f"Reviewed context\n{task.get('context', '')}\n"
        f"Fixed goal\ntheorem candidate {binders} : {task['statement']} :=\n"
        f"Proof by GPT\n{task['proof_by_gpt']}\n"
    )


def check_repair(batch, results, handoff):
    """Require a terminal receipt before a retry, including a same-route retry."""
    for task in batch["tasks"]:
        row = results.get(task["id"])
        require(row and row["key"] == identity(task) and row["status"] in
                ("lean_error", "needs_gpt", "prohibited", "invalid_output", "service_error",
                 "timeout", "excluded"), "Only terminal, unsuccessful tasks can be repaired")
        if handoff:
            require(row["client"] in ("kimi", "codex-kimi"), "Only failed Kimi tasks may hand off")


def assign(state, batch, run, retry=None, handoff=False, *, preview=False, policy=None):
    """Reserve all goals atomically. The submitter's optional preflight cannot claim any."""
    validate(batch)
    require(not handoff or retry, "A handoff requires a prior failed attempt")
    require(policy is None or (batch["mode"] == "paper" and policy in (FIRST, BALANCED)),
            "Only paper batches have a translation policy")
    with locked(state):
        ledger = state / "assignments.json"
        book = read(ledger) if ledger.exists() else {"owners": {}, "ids": {}, "pools": {}}
        mode = batch["mode"]
        pool = book["pools"].setdefault(mode, {"remaining": [], "blocks": 0})
        result = []
        for task in batch["tasks"]:
            name = f"{batch.get('issue', mode)}/{task['id']}"
            key = identity(task)
            previous = book["owners"].get(key)
            if retry:
                require(previous and book["ids"].get(name) == key and previous["run"] == retry,
                        "A repair must name the last attempt on the same task")
                if handoff:
                    require(previous["client"] in ("kimi", "codex-kimi"), "Only Kimi may hand off")
                selected = previous.get("retry_policy", BALANCED)
                if policy and policy != selected:
                    require(handoff and policy == FIRST, "Cannot change a reserved route")
                    selected = FIRST
                if mode == "paper" and previous["client"] in ("kimi", "codex-kimi"):
                    check_kimi_round(state, previous, handoff, selected)
                row = dict(previous, run=run, attempt=previous["attempt"] + 1, previous=retry,
                           handoff=handoff, client="codex" if handoff else previous["client"])
            else:
                require(not previous and name not in book["ids"],
                        f"Already assigned {name}. Inspect the original run before repairing.")
                selected = (policy or FIRST) if mode == "paper" else BALANCED
                if selected == FIRST:
                    # A dedicated reservation must never consume a pending comparison slot.
                    pool.setdefault("open_block", pool["blocks"])
                    pool["blocks"] += 1
                    allocation = dict(client="kimi", distribution="kimi-first", block=pool["blocks"])
                else:
                    if not pool["remaining"]:
                        pool["blocks"] += 1
                        pool["open_block"] = pool["blocks"]
                        pool["seed"] = secrets.token_hex(16)
                        pool["distribution"] = "1:1:1"
                        pool["remaining"] = list(BLOCK)
                        random.Random(pool["seed"]).shuffle(pool["remaining"])
                    allocation = dict(client=pool["remaining"].pop(), seed=pool["seed"],
                                      block=pool.get("open_block", pool["blocks"]),
                                      distribution=pool.get("distribution", "2:1:1"))
                row = dict(id=task["id"], key=key, run=run, attempt=1, **allocation)
                row["first_client"] = row["client"]
            if mode == "paper":
                row["retry_policy"] = selected
            book["owners"][key] = row
            book["ids"][name] = key
            result.append(row)
        if not preview:
            save(ledger, book)
    return None if preview else result


def proof_term(text):
    from formal_geyser.mathematical_artifacts import lean_tokens, prohibited_constructs
    from formal_geyser.registry import RegistryError

    text = text.strip()
    match = re.fullmatch(r"\x60{3}(?:lean4?)?\s*\n(.*)\n\x60{3}", text, re.S)
    if match:
        text = match[1].strip()
    if text == "NEEDS_GPT":
        return "needs_gpt", None
    if not re.match(r"^by\s", text) or SENSITIVE.search(text):
        return "invalid_output", None
    blocked = {
        "import", "namespace", "end", "section", "theorem", "lemma", "def", "axiom",
        "unsafe", "partial", "syntax", "elab", "macro", "macro_rules", "example", "instance",
        "set_option", "attribute", "native_decide", "run_tac", "run_elab", "run_cmd", "initialize",
    }
    try:
        if any(prohibited_constructs(text)) or blocked.intersection(lean_tokens(text)) or "#" in text:
            return "prohibited", None
    except RegistryError:
        return "invalid_output", None
    return "review", text


def candidate(batch, task, term):
    """The model controls no part of the declaration header or reference proposition."""
    import textwrap

    unit = "FgTrial" + identity(task)[:20]
    imports = "\n".join("import " + name for name in batch["imports"])
    statement = task["statement"].strip()
    binders = task.get("binders", "")
    source = (
        f"{imports}\n\nnamespace {unit}\n{batch.get('setup', '')}\n"
        f"def expected {binders} : Prop :=\n{textwrap.indent(statement, '  ')}\n\n"
        f"theorem candidate {binders} :\n{textwrap.indent(statement, '  ')} :=\n"
        f"{textwrap.indent(term, '  ')}\n\nend {unit}\n"
    )
    return unit, source


def targets(unit):
    return [{"module": "FgTrial." + unit, "theorem": unit + ".expected", "kind": "definition"},
            {"module": "FgTrial." + unit, "theorem": unit + ".candidate", "statement": unit + ".expected"}]
