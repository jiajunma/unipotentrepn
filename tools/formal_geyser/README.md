# Preview the BMSZ proof queue with FormalGeyser

[FormalGeyser 7412b42](https://github.com/ai4mathproject/formal-geyser/tree/7412b4228fb97f7d10999597afcf2239a42e6003)
can check the dependencies among the indexed GitHub issues offline. The stock
Lean service could not run on the XMU nodes tested. Use the [verification
ledger](../../lean/blueprint/papers/VERIFICATION.md) and the existing Lean
workflow for proofs.

[Guided Lean translations](GEYSERKEY.md) documents the separately authorized
`formal-geyserkey` adapter, CPU-only clients, exact proposition checks,
performance records and cleanup. The offline preview remains independent.

## Reading a plan

[preview.py](preview.py) reads saved issues and the paper index at a specified
Git revision. It checks the issue set, titles, priorities and completion
reasons. For open paper issues it also checks the objectives, prerequisites,
paper identifiers, order and page numbers. It builds a temporary TaskHub
with Git synchronization disabled. Task 0 coordinates the plan. Each
other task keeps its GitHub issue number. The script submits each draft twice
with the same key and checks that the second submission returns the same task.

- [dependencies.tsv](snapshot/dependencies.tsv) lists the open prerequisites.
  `DEPENDENCIES_CLEAR` means only that none of them remains open. Review closed
  references against the hypotheses used in the proof.
- [task-graph.json](snapshot/task-graph.json) contains only the endpoints
  of dependency links. Independent tasks such as the historical #6 appear
  in the full issue table. The script checks the complete task list and the
  graph separately, then checks the input gate for every open issue.
- [summary.json](snapshot/summary.json) gives the counts and the initialization
  status. If an unchecked entry already has a proof in the concordance
  (P or E), `review_before_assignment` lists it by issue. The corresponding
  draft asks for review of the ledger and any pending replay.
- The output directory also contains `issues-by-number.json` and every draft
  under `contracts/`. Each run uses a new database. Nothing starts a worker,
  assigns an issue, records a proof acceptance or changes GitHub.

External obligations such as [#24](https://github.com/jiajunma/unipotentrepn/issues/24)
have a work code and no numbered paper entry. The preview uses the objective
and dependencies from [work.tsv](../../lean/blueprint/papers/work.tsv).
It checks that the issue mentions each prerequisite. The **Lean statement**
section must link at least one declaration. Each name and module must match a
definition or inductive type in [replays.tsv](../../lean/blueprint/papers/replays.tsv).
This includes structures such as `RootGeometry` in
[#28](https://github.com/jiajunma/unipotentrepn/issues/28) and the three
declarations in [#32](https://github.com/jiajunma/unipotentrepn/issues/32).
These checks leave the proof open. Only explicit prerequisites become graph edges.
For example, #24 waits for #22 and #23. Its parent #13 is an application.
For these issues, `unchecked_ids` lists the declaration names in issue order and
`unchecked_count` counts the unchecked steps under **Completion**.
The summary includes those steps in `unchecked` and reports their subtotal in
`external_unchecked`.

### A historical example

The [saved issues](snapshot/issues.json) were read on 29 December 2026 UTC
at [project revision 3a0de85a](https://github.com/jiajunma/unipotentrepn/tree/3a0de85a90559114f15b24c82723480780896858).
There were 18 open issues with 172 unchecked boxes. The 19 prerequisite edges
held nine issues and left nine clear. The graph had no cycles. The independent
Lean readiness check returned `LEAN_INITIALIZATION_REQUIRED`. All 19 task IDs
survived a repeated publish. There were zero workers, runs and acceptances.

The [draft for issue 6](snapshot/06.json) illustrates why a second check
matters. [JAMS Definition 6.6, p. 35](https://doi.org/10.1090/jams/1082)
uses a maximal J-stable totally isotropic subspace X and its Cartan opposite
Y = L(X). The [nearby declarations](snapshot/issue-6-nearby.json) found in
the original survey included `NativePlane.Y`, which has type `Gram.Witt`.
The [subspace argument](../../lean/CombUnipotent/Orbit/MaximalIsotropic.lean),
[split criterion](../../lean/CombUnipotent/Theory/SiegelSplit.lean) and
[comparison with the inducing plane](../../lean/CombUnipotent/Theory/SiegelSplitPlane.lean)
were subsequently merged in [687e3773](https://github.com/jiajunma/unipotentrepn/commit/687e3773442a82bd7a3f72157a7272e2ecf9ab6c).
With the issue still unchecked at that revision, the preview flagged A-6.6
for review. After [R125](https://github.com/jiajunma/unipotentrepn/blob/a88d4f22cbf496cf8969de88eb0566c7bd73d487/lean/blueprint/papers/replays.tsv#L1091-L1130)
verified all 40 declarations, [issue 6](https://github.com/jiajunma/unipotentrepn/issues/6)
was closed. The next import omitted its draft.

## Why the service could not start

| Check | Result at the reviewed revision |
|---|---|
| [Service startup](https://github.com/ai4mathproject/formal-geyser/blob/7412b4228fb97f7d10999597afcf2239a42e6003/src/formal_geyser/coordination/cli.py#L708-L727) | On cu018 and cu067, `serve --no-resume` exited 1 because the unified cgroup v2 hierarchy was absent. Other nodes may differ. |
| [Lean and Mathlib](https://github.com/ai4mathproject/formal-geyser/blob/7412b4228fb97f7d10999597afcf2239a42e6003/docs/initialization.md) | The importer rejected the earlier 4.37.1 pin for both supported baselines, 4.34.0 and 4.35.0. Use the [project toolchain](../../lean/lean-toolchain) and [Lake manifest](../../lean/lake-manifest.json). |
| [Library layout](https://github.com/ai4mathproject/formal-geyser/blob/7412b4228fb97f7d10999597afcf2239a42e6003/docs/mathematical-artifacts.md) | The tracked root and library at 3a0de85a had 7,459 Lean files. None had the same-stem Markdown companion required for a managed Library module. The blueprint uses TeX. |
| [Codex preflight](https://github.com/ai4mathproject/formal-geyser/blob/7412b4228fb97f7d10999597afcf2239a42e6003/src/formal_geyser/bootstrap_codex.py#L21-L43) | The required version was 0.177.3. The site package metadata reported 0.180.0. No model was invoked. |
| [Git synchronization](https://github.com/ai4mathproject/formal-geyser/blob/7412b4228fb97f7d10999597afcf2239a42e6003/src/formal_geyser/coordination/git_sync.py#L55-L70) | The publisher manages a Library and public coordination state. It does not import GitHub issues. Leave it disabled on this repository to preserve files outside that layout. |

## Reproduce the preview

Use a checkout with the recorded Git history and an editable FormalGeyser
installation. From the root of this repository on the login node, prepare a
separate environment on shared storage. The experiment used Python 3.13.14.

```bash
work=$(mktemp -d "$HOME/fg-preview.XXXXXXXX")
git clone https://github.com/ai4mathproject/formal-geyser.git "$work/fg"
git -C "$work/fg" checkout --detach 7412b4228fb97f7d10999597afcf2239a42e6003
(cd "$work/fg" && UV_PROJECT_ENVIRONMENT="$work/env" uv sync --frozen --no-dev --python 3.13.14)
py="$work/env/bin/python"
sbatch --output="$work/preview-%j.log" tools/formal_geyser/preview.sbatch "$py" "$work/plan"
```

The batch job clears proxies and uses a temporary home and database. Check the
job exit code with `sacct -j JOB_ID -o JobID,State,ExitCode,Elapsed` and read
its log. By default the preview checks the [SHA-256 digests](snapshot/SHA256SUMS)
of all 23 outputs, including every draft. The checked-in examples are a subset.
For a separate compatibility test, submit
`sbatch --output="$work/probe-%j.log" tools/formal_geyser/probe.sbatch "$py"`.
It tests the local pins and a disposable general task. It tests service refusal
only when the unified hierarchy is absent.

### Use another snapshot

On the login node, export exactly the numbered issues in `work.tsv` at the
revision being reviewed. The following example uses GitHub CLI and jq.
Keep the JSON in the shared work directory. The compute node needs no network
access or GitHub credentials.

```bash
set -o pipefail
rev=$(git rev-parse HEAD)
git show "$rev:lean/blueprint/papers/work.tsv" | tail -n +2 | cut -f3 |
  while read -r number; do
    gh api "repos/jiajunma/unipotentrepn/issues/$number" \
      --jq '{issue_number: .number, title, body, updated_at, display_url: .html_url, state, state_reason, comments}' || exit 1
  done | jq -s . > "$work/issues.json"
sbatch --output="$work/current-%j.log" tools/formal_geyser/preview.sbatch \
  "$py" "$work/current" --revision "$rev" --issues "$work/issues.json"
```

Supply both flags together and choose a new output directory for every run.
GitHub issues can change independently while the export is in progress.
Check timestamps and the [live queue](https://github.com/jiajunma/unipotentrepn/issues)
before assigning work. The preview never updates an existing TaskHub.

### Preview a single proof chain

When unrelated issue edits and index updates land at different times, add
`--focus 9` to the command using `--issues` and `--revision`. Supply the
complete indexed snapshot. The preview checks the selected open issue,
all its open prerequisites recursively, and the status of the closed
references on that path. Repeat `--focus` to take the union of several
chains. The summary records the requested roots in `focus` and all
reviewed issue numbers in `scoped_issues`. The counts, contracts and
TaskHub graph cover just that scope. Omit `--focus` for the full check.

The historical example always uses the full index. The selection tests
also read the historical issues and commit. Run them on a CPU node with
`"$py" -I -B -m unittest discover -s tools/formal_geyser`.
