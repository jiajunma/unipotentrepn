#!/bin/bash
#SBATCH --account=yushilingroup
#SBATCH --partition=cpu
#SBATCH --job-name=fg-compat
#SBATCH --ntasks=1
#SBATCH --nodes=1
#SBATCH --cpus-per-task=1
#SBATCH --time=00:05:00
#SBATCH --output=fg-%j.log
set -euo pipefail
umask 077
unset HTTP_PROXY HTTPS_PROXY ALL_PROXY http_proxy https_proxy all_proxy NO_PROXY no_proxy
export PATH=/usr/bin:/bin PYTHONDONTWRITEBYTECODE=1 PYTHONNOUSERSITE=1
work=$(mktemp -d "${TMPDIR:-/tmp}/fg-compat.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export HOME="$work" TMPDIR="$work" CODEX_HOME="$work/unused"
python_exe=$1
taskctl=("$python_exe" -I -B -m formal_geyser.coordination)

"$python_exe" -I -B - "$work" <<'PY'
import json
import sys
from pathlib import Path

from formal_geyser import bootstrap, cgroups
from formal_geyser.bootstrap_pins import BASELINES
from formal_geyser.coordination.models import AUDITED_CODEX_VERSION

work = Path(sys.argv[1])
print("Required Codex version", AUDITED_CODEX_VERSION)
for baseline in BASELINES:
    try:
        bootstrap._seed_versions(Path("lean"), baseline)
    except ValueError as error:
        print("Import refused", error)
    else:
        print("Version check passed for", baseline.lean_version)
try:
    print("Unified cgroup", cgroups._own())
except cgroups.Unavailable as error:
    print(error)
    (work / "unavailable").touch()

issues = json.loads(Path("tools/formal_geyser/snapshot/issues.json").read_text(encoding="utf8"))
issue = next(i for i in issues if i["issue_number"] == 6)
draft = {
    "domain": "general",
    "kind": "work",
    "title": issue["title"],
    "objective": "Read-only compatibility check. Do not execute work or publish results.",
    "context": issue["body"],
    "acceptance_policy": "general.peer@1",
    "priority": 1,
}
(work / "draft.json").write_text(json.dumps(draft), encoding="utf8")
PY

"${taskctl[@]}" init "$work/hub" --domain general --name "BMSZ compatibility test" \
    --codex-home "$CODEX_HOME" > /dev/null
taskctl+=(-p "$work/hub")
for attempt in first repeat; do
    "${taskctl[@]}" tasks publish "$work/draft.json" --key bmsz-issue6-sample > "$work/$attempt.json"
done
"${taskctl[@]}" tasks list > "$work/tasks.json"
"${taskctl[@]}" workers list > "$work/workers.json"
"$python_exe" -I -B - "$work" <<'PY'
import json
import sys
from pathlib import Path

def read(key):
    return json.loads((Path(sys.argv[1]) / f"{key}.json").read_text(encoding="utf8"))

assert read("first")["id"] == read("repeat")["id"]
assert len(read("tasks")) == 1 and not read("workers")
print("Repeated publish returned the same task ID. One draft, zero workers.")
PY

# Exercise the expected refusal only when the required hierarchy is absent.
if [[ -f "$work/unavailable" ]]; then
    rc=0
    timeout 12s "${taskctl[@]}" serve --no-resume --port 28917 \
        2>"$work/serve.err" > /dev/null || rc=$?
    printf 'serve --no-resume exited %s\n' "$rc"
    test "$rc" = 1
    grep -F 'This system has no unified cgroup v2 hierarchy' "$work/serve.err"
else
    echo 'Unified hierarchy present. Skipping service startup.'
fi
