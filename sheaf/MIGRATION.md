# SHEAF migration

[Tracker #811](https://github.com/jiajunma/unipotentrepn/issues/811) · [Dependencies and owners](../lean/blueprint/papers/issues.md#sheaf-migration) · [Work table](../lean/blueprint/papers/work.tsv)

## Active proof work

On 31 December the owner reopened formalization through SHEAF in
[#841](https://github.com/jiajunma/unipotentrepn/issues/841). Start with the
key theorems and their first available mathematical prerequisites, followed
by every theorem with a complete written argument. Use the isolated production
workspace and Kimi for ordinary statements and all proofs. The historical
workspaces stay paused throughout reconciliation. Track all attempts by role
and goal, including those made before migration.

Use the [Lean library index and history check](LIBRARY.md) to find a
declaration, its owner, its dependencies and the replay records to review.
A complete paper argument still requires a comparison of the statements
and all remaining inputs.

The [cycle proof routes](CYCLES.md) join the companion, graded
comparisons and historical statements. Keep the choice of a proof route
separate from the status of the corresponding theorem.

## Baseline

The owner paused ordinary proof production on 31 December 2026. The frozen
public baseline is [ac9ba392d](https://github.com/jiajunma/unipotentrepn/tree/ac9ba392d).
Use an independent worktree for migration. Leave the two active proof branches,
the primary checkout and their staging areas intact. Keep the dispatch stop in
place on the old SHEAF workspace. A cancelled job can leave a valid reply or a
partial file. Reconcile the request, role, goal and output before any retry.

## Order and scope

1. M01–M03 protect working copies and private receipts, inventory the source
   corpus and reconcile the existing graph. Keep original contributions and
   all prior attempts, including those without a published declaration.
2. M04–M07 specify node identities, extend SHEAF to the whole library and
   register paper scopes, declarations and kernel records. Before M07,
   [#830](https://github.com/jiajunma/unipotentrepn/issues/830) removes
   the shared assumption class. Preserve each independent result. Keep
   conditional deductions attached to their precise mathematical inputs
   and retain the original identities of historical checks.
   [#840](https://github.com/jiajunma/unipotentrepn/issues/840) updates
   Mathlib and Lean together. Recheck the library before recording the new
   inventory. Historical replay evidence retains its original pins.
3. M08–M11 join the cycle companion, the JAMS and Counting arguments, and
   their shared inputs. Preserve each independent route and correction.
   [#839](https://github.com/jiajunma/unipotentrepn/issues/839) gives every
   corrected assertion its own DAG target. Check the source text, including
   parts, unnumbered statements and claims in remarks, against the actual
   roots. Keep superseded statements only as source history.
4. M12–M14 coordinate claims across drafts, check the statement and definition
   closure and generate views of the remaining work.
5. M15–M18 exercise three proof chains, compare the inventories, clean only
   verified redundant state and publish the operating procedure.

The migration must preserve all numbered entries and all existing sources,
including definitions, open tasks and partial arguments. Keep proof status at
the scope in the [concordance](../lean/blueprint/papers/entries.tsv). A matched
Lean name or an imported proof step leaves that scope unchanged. Respect the
[project category and unitarity rules](../AGENTS.md#representation-classification-counting-and-unitarity).

## Recovery

The coordinator keeps a private numbered worktree inventory, full Git bundle,
per-worktree index, staged and unstaged patches, working files, the SHEAF
source snapshot and the model history on shared storage. Keep these materials
out of Git. The bundle includes temporary refs for detached heads. Verify its
digest and restore into an empty bare repository before using the recorded
commit to create an isolated worktree. Apply the staged patch with
`git apply --index --binary`, then the unstaged patch with `git apply --binary`
when the respective patch is nonempty. Restore reviewed untracked files from
the working archive. Compare the resulting diffs, index and file inventory
against the saved originals. Recover partial or ignored artifacts separately
from the retained workspace. Never overwrite an active worktree.

If a cutover check fails, pause dispatch, keep the published history, and
reproduce the discrepancy at the last checked revision. Use a reviewed
corrective commit for any published change. Compare source paths, pins,
imports, target specifications and prior attempts before reopening work.
Do not delete an original with unverified contents.
