# Project instructions

Use the user's language in conversation. Write GitHub issues, checklists,
progress notes, project documentation and Lean doc comments in English.
Preserve notation, paper identifiers and links.

## SHEAF migration freeze

[Migration #811](https://github.com/jiajunma/unipotentrepn/issues/811) takes precedence
over all ordinary proof production until the checked cutover. Do not claim,
submit, retry or publish ordinary proof tasks. Preserve interrupted work.
Only migration, backup and acceptance checks may run. Follow the
[migration plan](sheaf/MIGRATION.md).

## Representation classification, Counting and unitarity

- For both papers, use $(\mathfrak g,K)$-modules and unitary representations
  as the primary objects. Avoid Casselman–Wallach theory wherever possible.
  For induction, oscillator models, pairings and intertwiners, prefer direct
  arguments on the pair or a concrete unitary Hilbert space. When a step
  needs smooth vectors, prove the required property in that model.
- Classify representations throughout the project as $(\mathfrak g,K)$-modules,
  including the classical groups and spin groups in both papers. For each
  parameter construct the pair, prove simplicity, determine exactly when
  two parameters give isomorphic pairs and prove exhaustion in this category.
  Retain the action of the full compact group when testing isomorphism.
- Work on *Counting and reduction* entirely in the category of admissible,
  finitely generated $(\mathfrak g,K)$-modules. Count isomorphism classes
  of simple pairs. Retain the full compact group, including components and
  covering kernels. Form blocks, tensor actions, coherent families, induction
  and subquotients in this category.
- Do not work on the equivalence between the $(\mathfrak g,K)$-module
  category and the Casselman–Wallach (CW) category. Do not prove,
  formalize, assume or schedule this equivalence or general smooth
  globalization as a project prerequisite. This applies to the blueprint,
  Lean, issues and task selection, including historical issue #40.
- Treat unitarity separately. Construct the invariant positive form on the
  pair module and obtain the unitary representation of the specified group.
  Check the compact action, components and covering kernel.

## Publish all results to `main`

**Merge every completed result into `main` after the relevant checks.**
Commit and push each major change promptly. Smaller results may travel in
the same checked batch. This includes proofs, code, tooling, project
instructions and documentation. Before finishing, verify that remote
`main` contains all completed work, including results from private worktrees.

- **Do not use GitHub Actions.** Include `[skip ci]` in the subject of every
  commit, including merge commits. Before pushing, check the outgoing
  subjects with `git log --format=%s origin/main..HEAD`. Do not dispatch,
  rerun, monitor or wait for workflows.
- Run the relevant checks on XMU. Use Slurm for Lean, Lake, kernel replay
  and blueprint builds. Report the checked revision, scope, job IDs and
  results. Confirm publication separately with Git.
- Check `git status --short --branch` and the relevant diffs first. Preserve
  other sessions' files, staged changes and jobs. Isolate overlapping work
  in a separate worktree when needed. Stage only the intended changes and
  review the exact diff before committing.
- Integrate with the latest `origin/main`, rerun any checks affected by
  integration and review all outgoing commits. Respect explicit user limits
  and branch protections. Never force-push or publish unrelated changes.
- Confirm that the remote `main` contains the commit and report its hash and
  the checks performed. If publication is blocked, report the blocker and
  what remains unpublished.

## Choose the checks for the task

- For documentation, check links, examples and changed claims against their
  sources. Editing prose alone needs no proof issue or kernel replay.
- For Python and tooling, run the relevant tests. Historical computations
  can illustrate a claim but cannot establish a Lean result.
- Before editing Lean, use `lean4:lean4` and check the current
  [Lean 4 Skills main](https://github.com/cameronfreer/lean4-skills/tree/main)
  once per session from a networked host. If offline, report the missing
  comparison and use the installed skill. Keep the project's Lean and
  Mathlib pins. Do not add global `@[simp]` rules to project declarations.
  Prefer explicit rewrites or `simp only` for project lemmas.
- On XMU, follow [the cluster rules](#xmu-execution) for all of these tasks.

## Mathematical reviews

**Prove the claim in its full stated range.** Start from the original
statement and the hypotheses used at its application. Give the argument
step by step, check the hypotheses of each cited result and cover the
boundary cases. Identify any unproved implication explicitly.

If a step fails, explain the gap and its effect on the main theorem first.
Then give the corrected statement, prove it and check each affected use.
Distinguish a gap in a proof from a false conclusion.

Trace the proof directly from the general hypotheses. Do not search for
examples, enumerate low ranks or run numerical tests to check the proof
or locate a gap. A rigorous counterexample can disprove a statement.
The correction still needs a general proof. For a proof by exhaustion,
first prove that the cases cover the entire stated domain.

## Choosing and reporting proof work

When asked to continue formalization, check the [work table](lean/blueprint/papers/work.tsv),
live issues and active claims. Claim the highest-priority available task
whose prerequisites are met. If the main application is blocked, identify
the missing implication and work on its first available prerequisite.
Respect the scope the user has chosen and avoid duplicating another
session's work.

**Write the complete mathematical proof in words before translating it
into Lean.** Fix the statement and hypotheses for each step. Use
[Formal Geyser](tools/formal_geyser/GEYSERKEY.md) to translate independent
steps in batches. Review each candidate and verify the integrated proof
on Slurm. If a Lean check fails, distinguish an elaboration error from a
missing mathematical argument. For a mathematical gap, explain the effect
on the application, repair the written proof and then resume translation.

When using SHEAF, reserve Codex for definitions and the statements of
target theorems and explicitly selected key theorems. Give Kimi ordinary
lemma statements and all proofs, including the proofs of key theorems.
Have Kimi check each drafted statement against the
[statement checklist](tools/formal_geyser/KIMI_STATEMENTS.md) and correct
it in the same turn. Keep the self-check receipt separate from Lean.
Review the actual signature before sending it for proof. When a new error
recurs or suggests a reusable check, add a short rule based on the
diagnostic and sync the checklist to the SHEAF workspace before planning.

Allow up to four attempts per unchanged goal and role, including the first.
The dedicated #799 workspace has an eight-attempt limit. Keep prior
attempts and count statements and proofs separately. Stop on success.
For a failed translation, give Kimi the reviewed diagnostic and retry
only that task. Ask Codex to review the statement or proof after the
applicable limit. A repeated check, a missing dependency or a service
failure does not consume an attempt. Preserve the attribution records.
Apply the [project rule for Kimi](#kimi-usage) to all SHEAF stages.

Report what is proved, what remains conditional and which open task has
highest priority. For the Howe correspondence, report the correspondence
theorem separately from occurrence, nonvanishing and its applications
to cycles and unitarity. Identify the outstanding hypotheses and issues
for each application under review.

## Paper proofs

1. **Identify the remaining claim.** Read the relevant rows of the
   [verification ledger](lean/blueprint/papers/VERIFICATION.md),
   [concordance](lean/blueprint/papers/entries.tsv) and
   [issue index](lean/blueprint/papers/issues.md), then check the live issue.
   Follow the [editions and corrections](papers/README.md) for the published
   JAMS *Construction and unitarity* and v4 of *Counting and reduction*.
   Trace the application back to the hypotheses it actually needs.
2. **Link the issue before implementation.** Reuse or open a GitHub issue
   for each proof, port or comparison. Split large arguments into checkable
   tasks. Link prerequisites and the parent application. Give the source,
   corrected statement, intended Lean declaration and completion checks.
   Update the [work table](lean/blueprint/papers/work.tsv) and issue index
   when tracked tasks or their dependencies change.
3. **Define the objects, then state the claim in Lean.** Specify the groups,
   modules, representations, maps, parameter ranges and boundary cases.
   Prove comparisons between models. Reuse project and Mathlib results first.
   When another library supplies a needed proof, port the relevant definitions
   and proof directly under compatible terms. Adapt the port to the project's
   current Mathlib version and fix routine compatibility issues in the same
   change. Record the source, revision, license or permission, attribution
   and changes. Check the port and its applications with the pinned toolchain,
   including the hypotheses, conventions and axioms.
4. **Make external inputs explicit.** Give each needed external theorem a
   named Lean statement on the intended objects with all hypotheses. Link
   each unproved input to its own proof issue before use. Prove conditional
   deductions from explicit, minimal hypotheses and show how they apply.
   Never assume the paper's conclusion through a definition, model field,
   instance or new axiom.
5. **Discharge inputs in dependency order.** Apply each proof at its call
   sites, recheck affected results and update the outstanding hypotheses.
   Keep restricted cases, conditional deductions, statements and open
   questions distinct in the [paper index](lean/blueprint/papers/README.md).

### Retiring `LocalAssumptions`

- Treat [`LocalAssumptions`](lean/CombUnipotent/LocalAssumptions.lean) as
  temporary. Add no fields, new dependencies, replacement bundles or blanket
  instances. Membership in an arbitrary `LocalData` set cannot justify a
  mathematical hypothesis. Trace each field to the concrete application,
  reuse proved cases and state the remaining cases separately.
- Keep any temporary `by sorry` draft outside verified import paths. Mark
  the draft and all its dependents unfinished. Preserve existing conditional
  proofs while replacing callers incrementally. Remove unused parameters,
  then obsolete fields, registrations and forwarding code after the last use.
  Delete the class when its last caller has migrated.
- Before claiming an end-to-end proof, inspect the statement, instances,
  model constructions, comparisons and transitive dependencies. Rule out
  empty registrations and hidden assumptions. Require the full corrected
  range, no `LocalAssumptions` dependency and only the paper's hypotheses.
  Require fresh kernel replay evidence and `#print axioms` or its equivalent.
  Only `propext`, `Classical.choice` and `Quot.sound` are allowed. A clean
  axiom list alone cannot discharge hypotheses.

## Proof verification and delivery

- [Reuse verified work](lean/blueprint/papers/VERIFICATION.md#reusing-evidence)
  when the source, imports, build options, pins, declaration kind and statement
  specification match the checked revision. Include local changes in the
  comparison. Pass reviewed batch IDs and affected modules to
  [`Replay.lean pending`](lean/blueprint/papers/Replay.lean). Recheck affected
  targets and any with missing or invalid evidence. A revised paper also
  requires a new mathematical comparison.
- For each new verified batch, review `Replay.lean record` output before
  appending it once to [`replays.tsv`](lean/blueprint/papers/replays.tsv).
  Record the checked revision, scope, reason for any repeat and open inputs
  in the ledger. Keep raw receipts, private manifests and caches out of Git.
- Keep [the root import](lean/CombUnipotent.lean) connected to every library
  module. For each proof batch, check the affected blueprint passages
  against the Lean declarations, including their statements, hypotheses,
  dependencies and proof status. Check the affected paper entries as well.
- **Run the full blueprint completeness check only when completing a major
  issue.** At that point check that [the chapter list](lean/blueprint/src/content.tex)
  includes each chapter exactly once and run [the reader](lean/blueprint/Reader.lean)
  across the blueprint. Generate a PDF only on request or when the task
  specifically requires checking the rendered document.
- The reader requires a unique `\label`, a
  `\lean` reference and a standalone `\leanok` for each definition and
  theorem-like statement. Follow each theorem, lemma, proposition or corollary
  immediately with a proof containing its own `\leanok`. Name any remaining
  hypotheses and retain the conditional status. Keep unfinished work out of
  these verified environments.
- For each proof milestone, update the affected blueprint and paper entries
  before committing. After pushing to `main`, record the commit, proof scope
  and remaining inputs on the issue. Close it only after verifying its full
  corrected scope. Promptly report any gaps and the next step to the user.

## XMU execution

Read the local supplement at `$(git rev-parse --git-path info/AGENTS-hpc.md)`
when present. Use the login node for editing, synchronization, dependency
preparation, planning and job submission. Run Lean, Lake, LSP, replay,
substantial tests and benchmarks on Slurm CPU nodes. Prepare the pinned
toolchain and caches in advance. Unset `HTTP_PROXY`, `HTTPS_PROXY`, `ALL_PROXY`
and their lowercase forms in jobs. Keep builds and checks offline. Never
print, log or commit credentials. For every job check the log and
`sacct -j JOB -o JobID,State,ExitCode,Elapsed`. Require `COMPLETED` and `0:0`
before reporting success.

The project exempts **all CPU time**, including non-Lean work and delegated
reviews, from rate lookups, estimates, approval requests and cost reports.

### Kimi usage

The project has ample Kimi tokens. Use Kimi freely for authorized work
and run independent tasks in parallel. Do not price Kimi tokens, estimate
or report their monetary cost, reserve funds for them, or gate Kimi work
on a token price or a monetary estimate. This standing rule applies to
all Kimi requests and retries across sessions.

Keep the existing authorization, data review, service limits, concurrency
controls, attempt tracking and proof verification. Keep usage receipts
for provenance and performance analysis. Budget rules for other model
services and other resources are unchanged.

### Lean checks on XMU

Check `squeue --me` and reuse compatible workers. Allow one writer per
Lake tree across all queues. Use a stable copy or compare the inputs
before submission and after completion.

For a **single file**, work in `lean/`. Preview
`~/.local/bin/lean-cpu --dry-run check File.lean` and omit `--dry-run` to
submit. Build changed imports first with `lean-cpu build +CombUnipotent.Module:olean`.

For **planning and verification**, read the shared `lean4hpc` skill,
`references/operations.md` and `references/portable.md`. Run its subcommands
with `~/.local/bin/lean4hpc -P lean` from the repository root. Manifest paths
are relative to the current directory. Local `lean/hpc/` examples may be absent.

1. Check `diagnose` and `status`. Run `impact CombUnipotent MODULE` before
   shared changes. Review `locate CombUnipotent NAME` suggestions and group
   fully qualified names by owner in a private JSON target list.
2. Preserve independent `statement` specifications and `projection_of` checks.
   For named instances request `"kind": "instance"` and inspect
   `evidence.is_instance` and `evidence.kind`. Use `blueprint` with `--specs`
   for reviewed statements. `--exclude-index` filters only names. Compile
   `field-paths` probes on CPU nodes and inspect hypotheses and models
   even when no path appears.
3. Review `plan TARGETS`. Skip empty batches. For changing inputs use
   `freeze TARGETS`, then pass its `project` to `-P` and `targets_file` to
   `run`. Both `run TARGETS` for development and `run TARGETS --fresh` for
   final verification may submit a job. Never duplicate a pending request.
   Resume with `submit` only if work remains and the previous worker has exited.
4. Match the request ID, job log and input revision. For final checks require
   `result REQUEST --fresh` on the same project. On `job-unconfirmed` check
   the original job. For a frozen run add `--compare-with /path/to/original/lean`
   before claiming the live sources passed. Verify each declaration, specification
   and axiom list. Every final `replay.cache_hit` must be false even when
   `build_cache.hit` is true.

A batch covers only its listed targets. Before **library-wide verification**,
run `coverage CombUnipotent --strict`. The scan includes untracked sources.
Investigate missing imports and check extra roots separately. Confirm the
modules loaded by Lean with [the audit](lean/blueprint/Audit.lean). Use the
[build and blueprint commands](.github/workflows/blueprint.yml) only as a
reference for offline Slurm jobs.

### Delegated reviews

Only delegate when authorized. Follow the site supplement for approved
client-specific network access. For `codex-slurm`, read its skill, check
`doctor` and the queue, then use `plan`, `submit`, `status` and `result`.
Keep one budget group across related requests and retries. Run additional
clients only on Slurm CPU nodes using the approved external service.
Never run local models.

Share only reviewed read-only attachments. Check hashes and scope, using
`--compare-with` and original relative paths for archived inputs. Verify
`external_turn_completed`, actual replies (`children_with_reply`), attachment
reads and peak concurrency. Check `child_matches_answer` for an exact
single-child quotation. Independently verify mathematical drafts in Lean.
