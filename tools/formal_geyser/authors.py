#!/usr/bin/env python3
"""Count final reviewed Lean proof bodies by translator and check Git attribution."""

import argparse
import collections
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
DEFAULT = ROOT / "lean/blueprint/papers/translation_authors.tsv"
NAMESPACE = "BMSZ.Counting.Analytic."
MODULE = "CombUnipotent.Analytic."
JAMS_MODULE = "CombUnipotent.Theory.JAMS"
JAMS_NAMESPACE = "BMSZ.Theory.Paper.JAMS."
SCOPES = ((MODULE, NAMESPACE),
          ("CombUnipotent.Orbit.Eigenflag.", "BMSZ.Orbit.Eigenflag."),
          ("CombUnipotent.LeviExtension.", "BMSZ.Theory.LeviExtension.CompactLift."),
          (JAMS_MODULE, JAMS_NAMESPACE + "Family."),
          (JAMS_MODULE, JAMS_NAMESPACE + "Minimal."), (JAMS_MODULE, JAMS_NAMESPACE))
AUTHORS = {"codex": "GPT", "kimi": "Kimi", "codex-kimi": "Kimi"}
FIELDS = ("series", "module", "declaration", "first_client", "final_client", "commit",
          "proof_sha256", "proof_lines")
ID = re.compile(r"[A-Za-z][A-Za-z0-9_']*")


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def scope(module, declaration):
    """Match one short theorem name in a reviewed module and namespace."""
    for prefix, namespace in SCOPES:
        if (module.startswith(prefix) and ID.fullmatch(module[len(prefix):])
                and declaration.startswith(namespace) and ID.fullmatch(declaration[len(namespace):])):
            return namespace
    raise ValueError("Unexpected module or namespace")


def check_namespace(text, namespace, record):
    """The reviewed JAMS, eigenflag and compact lattice files have one explicitly named namespace."""
    if namespace == NAMESPACE:
        return
    name = namespace.rstrip(".")
    bounds = list(re.finditer(r"^(namespace|end)[ \t]+(\S+)[ \t]*$", text, re.M))
    check(len(bounds) == 2 and bounds[0].groups() == ("namespace", name)
          and bounds[1].groups() == ("end", name)
          and bounds[0].end() < record["start"] < bounds[1].start(),
          "Wrong source namespace for " + name)


def proof_record(text, identifier):
    """Recognize the reviewed top-level theorem format. Fail on ambiguous input."""
    check(ID.fullmatch(identifier), "Unsupported declaration name")
    matches = list(re.finditer(r"^theorem " + re.escape(identifier) + r"(?=\s)", text, re.M))
    check(len(matches) == 1, "Expected one theorem " + identifier)
    start = matches[0].start()
    rest = text[start:]
    end = re.search(r"\n(?=(?:/[-!]|[A-Za-z@#]))", rest)
    check(end, "Missing declaration boundary for " + identifier)
    extent = rest[:end.start()].rstrip() + "\n"
    # These generated targets have explicit binders and a top-level by proof.
    match = re.search(r" :=\s*(by\b)", extent)
    check(match, "Unexpected proof syntax for " + identifier)
    body = extent[match.start(1):].rstrip()
    check("/-" not in body, "Review the block comment in " + identifier)
    lines = [line.partition("--")[0].strip() for line in body.splitlines()]
    count = sum(bool(line) and line != "by" for line in lines)
    check(count, "Empty proof of " + identifier)
    return dict(proof_sha256=hashlib.sha256(body.encode()).hexdigest(), proof_lines=count,
                theorem_sha256=hashlib.sha256(extent.encode()).hexdigest(),
                start=start, stop=start + len(extent), body=body)


def check_git(root, row, path, name, cache):
    commit, client = row["commit"], row["final_client"]
    check(re.fullmatch("[a-f0-9]{40}", commit), "Bad revision")

    def read_git(*args):
        if args not in cache:
            cache[args] = subprocess.check_output(["git", *args], cwd=root, text=True)
        return cache[args]

    original = path
    if row["series"] != "legacy100":
        read_git("merge-base", "--is-ancestor", commit, "HEAD")
        author, address, message = read_git("show", "-s", "--format=%an%n%ae%n%B", commit).split("\n", 2)
        check((author, address) == (AUTHORS[client], AUTHORS[client].lower() + "@formal-geyser.invalid"),
              "Wrong author for " + name)
        check("FG-Client: " + client in message.splitlines(), "Wrong route for " + name)
        check(re.search(r"(?<![\w'])" + re.escape(name) + r"(?![\w'])", message),
              "Declaration missing from commit message for " + name)
        def patch_for(file):
            return read_git("diff", "--no-ext-diff", "--no-color", "-U0", commit + "^", commit,
                            "--", str(file))

        patch = patch_for(path)
        if not patch and not read_git("ls-tree", "--name-only", commit, "--", str(path)):
            # A concurrent proof may have taken this module name before integration.
            # Only follow an unambiguous single-file translation in the same scope.
            files = read_git("diff", "--no-renames", "--name-only", "-z", "--diff-filter=AM",
                             commit + "^", commit, "--", "lean/CombUnipotent").split("\0")
            sources = [Path(f) for f in files if f.endswith(".lean")]
            check(len(sources) == 1, "Ambiguous original file for " + name)
            original = sources[0]
            module = ".".join(original.with_suffix("").parts[1:])
            check(original.parent == path.parent
                  and scope(module, row["declaration"]) == scope(row["module"], row["declaration"]),
                "Original module outside scope for " + name)
            patch = patch_for(original)
        check(re.search(r"^\+theorem " + re.escape(name) + r"(?=\s)", patch, re.M),
              "Commit does not introduce " + name)
    source = read_git("show", commit + ":" + str(original))
    reviewed = proof_record(source, name)
    check_namespace(source, scope(row["module"], row["declaration"]), reviewed)
    if original != path:
        moved = proof_record((root / path).read_text(encoding="utf8"), name)
        check(reviewed["theorem_sha256"] == moved["theorem_sha256"],
              "Changed declaration after move for " + name)
    check(reviewed["proof_sha256"] == row["proof_sha256"]
          and reviewed["proof_lines"] == int(row["proof_lines"]), "Commit mismatch for " + name)


def audit(rows, *, root=ROOT, git=False):
    files, cache, seen = {}, {}, set()
    totals = collections.defaultdict(collections.Counter)
    for row in rows:
        declaration = row["declaration"]
        module = row["module"]
        first, client = row["first_client"], row["final_client"]
        check(client in AUTHORS and first in AUTHORS and (first == client or client == "codex"),
              "Unknown attribution")
        namespace = scope(module, declaration)
        check(declaration not in seen, "Duplicate theorem " + declaration)
        seen.add(declaration)
        path = Path("lean", *module.split(".")).with_suffix(".lean")
        if path not in files:
            files[path] = (root / path).read_text(encoding="utf8")
        name = declaration[len(namespace):]
        record = proof_record(files[path], name)
        check_namespace(files[path], namespace, record)
        check(record["proof_sha256"] == row["proof_sha256"]
              and record["proof_lines"] == int(row["proof_lines"]), "Changed proof " + name)
        if git:
            check_git(root, row, path, name, cache)
        for group in ("all", AUTHORS[client], client):
            totals[group].update(theorems=1, proof_lines=record["proof_lines"],
                                 takeovers=int(first != client))
    check(seen, "No selected proofs")
    return {k: dict(v) for k, v in sorted(totals.items())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ledger", type=Path, default=DEFAULT)
    parser.add_argument("--series", help="restrict to a single recorded series")
    parser.add_argument("--git", action="store_true", help="check the publishing commits as well")
    args = parser.parse_args()
    with args.ledger.open(encoding="utf8", newline="") as stream:
        rows = csv.DictReader(stream, delimiter="\t")
        check(tuple(rows.fieldnames) == FIELDS, "Unexpected attribution ledger")
        result = audit([r for r in rows if not args.series or r["series"] == args.series], git=args.git)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
