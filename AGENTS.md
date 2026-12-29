# Project instructions

## Language

Write all GitHub issues and project documentation in English. This includes
issue titles, bodies, checklists, priority descriptions, progress notes,
the blueprint, the paper concordance, correction notes, and Lean doc comments.
Preserve mathematical notation, source identifiers, and links. Use the
user's preferred language for conversation.

## Proof work

- Check statements against the corrected papers. Use the published JAMS
  version of Construction and Unitarity and v4 of Counting and Reduction.
  Specify the admissible range and all hypotheses in each Lean statement.
- Distinguish proved results, conditional deductions, formal statements,
  and open questions. State external theorems explicitly in Lean and identify
  their scope in the blueprint. Gradually eliminate `LocalAssumptions` as
  described below.
- Use Lean for mathematical code and verification. Keep the proof, blueprint,
  paper index and GitHub issue in sync.
- The blueprint reader checks each statement and its proof separately.
  For a verified result, include `\leanok` in both environments. For a
  conditional proof, name the hypotheses in the statement and retain the
  corresponding status in the paper index. The marker alone never discharges
  an external input.
- Check the current upstream `main` of
  [Lean 4 Skills](https://github.com/cameronfreer/lean4-skills/tree/main)
  and use `lean4:lean4` before editing Lean.
- Verify each milestone, merge it into `main`, and push it. Report the
  result, checks, remaining gaps, and next step to the user immediately.
  Keep issues open until all parts of their corrected statements are covered.

## Issue-first workflow

Before implementing a proof, port or comparison, open or link the GitHub
issue that specifies the work. Split a larger argument into independently
checkable tasks and link their prerequisites to the parent. Give each task
a source, a precise statement, its intended Lean declaration and completion
checks. Formalize the statement as part of the decomposition, then solve the
issue. Record the proof, verified scope, remaining inputs and merged commit
on that issue. Reuse a matching issue instead of creating a duplicate.

## Formalization order

Follow these steps for each chain of results, including the coherent
continuation and annihilator variety arguments.

1. Read the corrected statements and trace the dependencies from the paper's
   application. Define the mathematical objects and their operations in Lean
   first. Reuse existing definitions and identify the actual groups, modules,
   parameter ranges and maps. Prove the comparison when changing models.
2. Give every external theorem a named, independently readable Lean statement
   with its full hypotheses and conclusion on the intended objects. Open or
   link a GitHub proof issue for each unproved statement before using it in
   the paper proof. Include its source, Lean declaration, prerequisites,
   intended applications and completion checks.
3. Prove the paper's results in Lean from those explicit statements. Show
   how each hypothesis is met. Record the remaining inputs and the conditional
   scope in the blueprint, concordance, verification ledger and issue.
   Keep the paper's conclusion out of definitions and input fields.
4. Work through the external proof issues in dependency order. Replace each
   discharged assumption with its proof, recheck affected paper results and
   review their remaining assumptions. Close the issue only when the entire
   specified range has been proved and verified. Apply the same process to
   any further external results needed along the way.

## Phase out `LocalAssumptions`

The goal is an end-to-end Lean proof of each corrected paper theorem from
its stated mathematical hypotheses alone. Treat `LocalAssumptions` as a
temporary interface for existing proofs. Do not add fields, introduce new
dependencies on it, or move the same obligations into another bundle.

1. Start at the paper theorem and follow its actual applications. For each
   field in use, identify the groups, representations, maps and parameter
   range that justify the claim. Membership in an arbitrary `LocalData` set
   alone does not establish these hypotheses. Reuse proved cases and state
   the remaining cases as separate named theorems linked to their issues.
2. To check an unfinished proof chain, a named theorem may temporarily use
   `by sorry`. Mark it and every dependent result as unfinished. Keep these
   drafts outside verified import paths. Never supply a blanket instance
   for arbitrary `LocalData`. Preserve verified conditional deductions with
   explicit, minimal hypotheses until the proofs are ready.
3. As each case is proved, apply the theorem directly and discharge its
   hypotheses at the call site. Remove unused instance parameters. Migrate
   shared callers incrementally, then delete the obsolete field, registration
   and forwarding code once no caller needs them. Retire the class when its
   last use is gone. Recheck affected results and update the blueprint,
   paper index, verification ledger and issue.
4. Before reporting end-to-end completion, inspect the final statement,
   model data and transitive dependencies. The final paper theorem must
   have no `LocalAssumptions` parameter. Construct the required models and
   prove their comparisons. Rule out hidden assumptions and vacuous cases
   from empty registrations. Require a fresh kernel replay and audit the
   theorem with `#print axioms` or the equivalent `lean4hpc` check. Only
   `propext`, `Classical.choice` and `Quot.sound` are allowed. A theorem
   depending on `sorryAx` or an unproved input, including through an
   instance, remains unfinished.

## Reuse completed work

- Start with the [verification ledger](lean/blueprint/papers/VERIFICATION.md),
  the [paper entries](lean/blueprint/papers/entries.tsv), and the live issue.
  Identify the remaining cases before editing or scheduling a check.
- When an upstream Lean library already proves a needed result, port the
  relevant definitions and proofs directly into this project. Adapt them
  to the current Mathlib version used here and fix routine compatibility
  problems as part of the port. Reuse Mathlib declarations when available.
  Record the source, revision, attribution, license information and changes.
  Check the ported declarations and their applications with the project
  toolchain, including the hypotheses, conventions and axioms.
- Reuse verified declarations when the source, dependencies, toolchain,
  statement specification and requested kind are unchanged. Do not repeat
  a completed proof or replay just because a new session or issue starts.
  Use the ledger's source review and Lean filter to select new or affected
  targets. A document edit alone does not require a kernel replay.
- After each milestone update the ledger with the checked revision, exact
  scope and remaining obligations. Record new replay evidence once. State
  the reason for any repeated check, including a changed dependency, a
  revised statement or incomplete evidence. Distinguish a verified conditional
  result from a proof of its hypotheses.

## XMU execution

On a configured checkout, read the site supplement in
`$(git rev-parse --git-path info/AGENTS-hpc.md)` if present. It gives local
commands, allocation details, and the restrictions on delegated work.

Use the login node for editing, synchronization, cache preparation, and job
submission. Run Lean, the language server, Lake, kernel replays, and substantial
tests on Slurm CPU nodes. Follow the local site instructions for the allocation
and authorized network access. Compute jobs must use local toolchains and
caches. Clear all proxy variables in the job environment.

For all CPU-node jobs in this project, including non-Lean jobs and delegated
reviews, skip CPU rate lookups, cost estimates, cost approval requests and
post-job cost reports. This overrides the general HPC cost rules for CPU time.
Still check job status, exit codes, logs and results. Separate rules for other
resources and external model services remain in force.

Use the shared `lean4hpc` installation for dependency planning, batch verification,
and final review. Read its skill and the operational and portable references first.
Check the queue, reuse compatible workers, and avoid concurrent writes to a Lake
build tree. Inspect downstream uses before changing shared declarations.
Do not resubmit pending work. Run these commands from the repository root with
the appropriate modules and local target files.

```sh
H="$HOME/.local/bin/lean4hpc"
squeue -u "$USER" -o '%i %j %t %R %Z'
"$H" -P lean diagnose
"$H" -P lean status
"$H" -P lean coverage CombUnipotent --strict
"$H" -P lean impact CombUnipotent CombUnipotent.Analysis.Joint
"$H" -P lean locate CombUnipotent BMSZ.Analysis.mixed_bound
"$H" -P lean plan lean/hpc/integrals.json
"$H" -P lean run lean/hpc/integrals.json --fresh
"$H" -P lean stats --limit 5
sacct -j "$JOB" -o JobID,State,ExitCode,Elapsed
"$H" -P lean result "$ID" --fresh
```

- Review the declaration locations suggested by `impact` and `locate`.
  Preserve any reviewed statement specifications. Check named instances
  with `kind` set to `instance`. Inspect `evidence.kind` for the actual
  declaration type and `projection_of` for projection proofs.
- Use `field-paths` to inspect registered inputs on a CPU node. Review the
  theorem statements and model data independently of the dependency paths.
  A missing field path does not settle whether an assumption is needed.
- Run strict coverage before library-wide verification. Plans include local
  changes. Check additional roots in independent copies and confirm the
  modules that Lean actually loaded. A target batch covers only its own list.
- Use fully qualified names and group targets by owning module. The local
  `lean/hpc` manifests cover foundation results, integral estimates, corrections,
  parameter ranges, matrix heights, coefficient bounds, continuity, and
  registered inputs. Use `blueprint` with `--specs` for reviewed statements.
  The name filter `--exclude-index` does not detect a change in a declaration.
- Use `run` for automatic submission and worker reuse. The default request
  uses one node, four cores, fifteen minutes and a sixty-second idle timeout.
  Resume an interrupted queue with `submit` only after confirming that the
  previous worker has exited. Check the job log, accounting record, exit code,
  request identifier, source revision, declarations and axioms.
- During development a shared dependency cache is useful. For the final
  review use `--fresh` on both `run` and `result`. Check `build_cache.hit`
  separately from `replay.cache_hit`. Every final replay must be fresh.
  Wait for the original job to exit on `job-unconfirmed`.
- If several contributors are editing shared inputs, use `freeze`, then run
  on the returned project and target file. Use `result ID --fresh --compare-with`
  against the working tree and inspect any changes. State which snapshot passed.
- Single-file CPU jobs may use `lean-cpu check File.lean` in `lean/` and
  `lean-cpu build +CombUnipotent.Module:olean` for dependencies. Inspect
  `--dry-run` first. Use the project batch procedure for large rebuilds.
  Keep legacy and shared request identifiers separate.
- Implement general scheduling improvements in the shared `lean4hpc` project.
  Update documentation and tests and check compatibility in another workspace.

## Delegated reviews

Follow the machine-specific instructions for authorized `codex-slurm` work.
Read its skill, check `doctor` and the queue, and use `plan`, `submit`,
`status` and `result`. Keep the same budget group for related work. Only use
the CPU partition and the authorized external model service. Keep credentials
out of logs. Do not launch local models or additional clients on the login node.

For shared reviews, give the children only reviewed, read-only attachments.
Record the actual number of replies, attachment reads and peak concurrency.
Verify `external_turn_completed` and `children_with_reply`. For an exact
single-child quotation check `child_matches_answer` too. Review the attachment
scope and hashes. Use `--compare-with` and the original relative paths for
historical snapshots. Verify all mathematical drafts independently with Lean.
