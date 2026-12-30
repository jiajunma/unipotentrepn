# Guided Lean translations with formal-geyserkey

This XMU adapter implements [#91](https://github.com/jiajunma/unipotentrepn/issues/91).
It accepts fixed Lean propositions with complete mathematical proofs supplied by GPT.
The supplied proofs, their source scopes and the resulting Lean terms need review by
GPT. Kimi Code and Codex with Kimi only translate the given arguments. They can
return `NEEDS_GPT` if a mathematical step is missing.

## Scope of the checks

1. The operator checks the corrected paper, ledger, live issue, overlaps with
   other work and prerequisites, claims the issue and saves the issue snapshot.
   The issue number is that of the parent in the paper index. Track linked
   proof issues in GitHub. No CLI action edits GitHub.
2. A CPU job verifies the snapshot against the pinned project tables using
   [the dependency preview](README.md). It requires an unchecked item on a
   dependency-clear issue. A second, disposable FormalGeyser 7412b42 TaskHub
   publishes one general translation contract per goal. The operator starts
   a run, registers a separate worker per contract and takes a fenced claim.
   Each worker checkpoints the outcome before the run stops. Receipts include
   contract, run, worker and attempt IDs. The stock Lean service has the
   [site limitations](README.md) described for the preview. The adapter makes
   no readiness or peer-acceptance claim. In particular, `accepted_proofs`
   records zero even when the independent verifier passes.
3. In paper mode Codex writes the mathematical proof, the Lean statement and
   its context. Kimi Code translates only the proof term at maximum effort.
   Codex inspects every candidate before Lean checks it and takes over failed
   translations. No Kimi client supplies a mathematical premise or a statement.
   Calibration and explicit paper comparisons (`--policy balanced`) shuffle one
   `codex`, one `kimi` and one `codex-kimi` per block. Dedicated Kimi tasks use
   their own block numbers and preserve pending comparison slots under a lock.
   The paper and calibration populations are separate. It reserves an entire
   batch before the first translation. It keys ownership by the issue and ID
   and by a digest of the binders and proposition with spaces removed. This
   catches a renamed identical text across runs. A reviewer must still check
   mathematical equivalence, changed notation and section variables. Use a
   stable name and explicit binders. No second route is sampled for comparison.
4. Inspect the entire generated Lean source before submitting it. The syntax
   and secret filters are additional checks. Lean elaboration can run code.
   Review the fixed imports, section setup, declarations and proof bodies.
   Each theorem is checked against a separate proposition definition.
5. An offline CPU job stages the Git import closure, pinned toolchain and
   dependencies in node-local scratch. One Lake writer builds the imports.
   Single-threaded Lean processes check independent files with read-only imports.
   The shared lean4hpc backend builds and inspects compiled candidates, verifies
   target equivalence, declaration kinds, modules and the axiom allowlist, and
   performs fresh kernel replay. Dependency archives exclude candidate proofs
   and replay markers.
6. A passing trial still needs semantic review and integration. Use the project
   workflow for the final file, including a separate fresh lean4hpc replay at
   the production declaration name, source comparison, ledger, blueprint,
   paper index and issue update.

## Site setup and use

Use the [pinned preview installation](README.md) with the frozen environment at
`~/.local/share/formal-geyserkey/env`. It uses a clean editable FormalGeyser
checkout and Python 3.13. The submission CLI uses the available Python 3.
The commands assume the installed `codex-slurm`, `lean4hpc`, the native Codex
executable, Kimi Code and the local private Kimi key file. Keep secrets out
of arguments, input files and logs. The site must have authorized the model
routes. Run `codex-slurm doctor` and check the user's queue before submitting.
Install Lean packages and prepare the site archives on the login host.

Only lightweight operations run on the login host. Jobs use the CPU partition
and the project account. All inference runs on external services. The CPU
nodes run API clients, the coordinator and Lean. Never load a model on a
cluster node. The site runner gives each GPT call a separate CPU
allocation, an empty project, a verified receipt and zero child agents. It uses
the approved official proxy and the Codex-specific Clash route. When available,
the runner selects the site's short CPU queue. Both Kimi routes use only the
official proxy to `api.moonshot.cn` with TLS. One uses a dedicated Kimi Code
agent and the other uses the native Codex binary with the Moonshot Responses
provider. They run with disposable homes, no tools or subagents, a single turn
and a runtime environment key. Never source the login proxy in a compute job.
Only the reviewed translation prompt goes to each service. Issue snapshots,
project files outside the approved context and credentials stay out of prompts.

Each Kimi client makes its own native HTTPS request through the published
site proxy. The adapter validates the local site configuration and leaves
TLS and hostname verification enabled in the client. A separate network
probe is unnecessary for these clients. A failed connection affects only
that task, and its service receipt remains visible. Retry affected tasks
on their assigned route. If the site is congested, limit simultaneous
Moonshot calls with `--concurrency`, independently of `--cpus`. The Codex
site worker retains its own mandatory route check.

For [#165](https://github.com/jiajunma/unipotentrepn/issues/165) the translator
checks Lean elaboration against the supplied proof and signatures before replying.
The same prompt policy applies on all routes. The temporary Kimi Code profile
[enables only the maximum level](https://www.kimi.com/code/docs/en/kimi-code-cli/configuration/config-files)
and requests `thinking.effort = max`. The Codex client requests `reasoning.effort = xhigh`
on the Moonshot Responses endpoint. The [published mapping](https://www.kimi.com/code/docs/en/kimi-code/models)
maps this to the highest K3.2 Flash setting. The adapter rejects a lower
effort setting before starting either translator. The request does not measure server
deliberation. The CSV stores `requested_effort`, `translation_policy` and `timeout_s`.
Only a separately reported counter populates `reasoning_tokens`. It is part of the
output total. Do not add it to that total or infer it from response latency.
Prior receipts retain their original policy and leave the new fields blank.

Use a private work directory and the current issue snapshot from the
[export procedure](README.md#use-another-snapshot). Create a JSON packet
with these fields.

| Field | Meaning |
|---|---|
| `mode`, `issue`, `revision` | `paper`, positive indexed issue number, full reviewed Git commit at project HEAD |
| `imports`, optional `setup` | List of Lean module names and fixed section setup |
| `tasks` | Array of independent items using only already available imports |
| `id`, `family`, `item` | Stable short name, analysis group and unchecked paper identifier |
| `binders`, `statement` | Optional explicit Lean parameters and required Lean proposition |
| `proof_by_gpt`, optional `context` | Complete GPT proof and reviewed supporting definitions or signatures |

[calibration.json](calibration.json) illustrates the simpler calibration format.
It omits `issue`, `revision` and `item`. Calibration contacts real services when
submitted. Use each goal once. Offline regression tests use synthetic packets
and never call the services.

```bash
umask 077
fg=tools/formal_geyser/fgkey.py
"$fg" run "$work/packet.json" -P . --issues "$work/issues.json" \
  --client-cpus 16 --site-concurrency 16 --concurrency 16 --cpus 32 --minutes 50 --timeout 600
"$fg" list
"$fg" status "$id"
"$fg" review "$id"
# Inspect every file under the returned candidates directory before signing off.
"$fg" verify "$id" --reviewed "$digest"
"$fg" status "$id"
"$fg" result "$id"
# Save the chosen proofs and their provenance in a separate working tree first.
"$fg" clean "$id"
"$fg" stats --mode paper --csv "$work/attempts.csv"
```

Choose limits to match the queue and available CPUs. The two model limits
bound outstanding site jobs and Moonshot API calls independently per batch.
`--cpus` bounds the later verification pool. `--timeout` bounds the model
request or single-file check (600 seconds by default). Lower it for allocations
of ten minutes or less. For 24 distinct goals under the equal distribution,
the example allows eight independent site jobs and sixteen Kimi clients on
the generation node. A packet of 32 can use all 32 verification cores.
Reduce the site count to leave room for jobs already in the queue.
By default a small packet scales the allocation down to the larger of
four and its task count, capped at `--cpus`. For a small packet with a
large changed import closure, `--cpus 32 --build-cpus 16` reserves at
least 16 cores in the verification job. The build floor must fit within
`--cpus`. It allows the single Lake writer to build several dependencies
in parallel. The number of proof checks still cannot exceed the number of
reviewed candidates. Model concurrency is unchanged. Compare the archived
`timing.dependencies`, `verification.build_cache.hit` and `lean_job.cpus`
to decide whether this helps the next batch.
For a large paper import closure, `verify --project-build SHA256` can
reuse the reviewed project's registered lean4hpc build seed. The CPU worker
compares the pinned environment and the registered checksum, then lean4hpc
checks the archive bytes before extraction. The project threshold still
applies. The receipt records the seed used, or null below the threshold.
Lake checks the imports against the staged sources. Candidate modules and
the fresh replay remain separate.

For project imports the verifier indexes the pinned Git tree once, then
reads only the source blobs in the import closure. With at least two CPUs
it can copy these sources while lean4hpc extracts the toolchain and
packages in separate directories. Both steps must finish before Lake
starts. A single CPU keeps the steps sequential. This optimization
applies to ordinary verification and early builds alike.

### Build imports during translation

For a paper packet with expensive imports, add `--overlap-build` to `run`.
Look for similar previous packets with high `timing.stage` or
`timing.dependencies`, especially those using a registered project seed.
Small import closures can leave the verifier idle for most of translation
and review. Keep the default schedule for those packets.
When using a registered project seed, pin its checksum at this point.
For example, for an already reviewed packet and seed, start one run with

```sh
"$fg" run "$work/packet.json" -P . --issues "$work/issues.json" \
  --overlap-build --project-build "$seed" --client-cpus 4 --concurrency 4 \
  --cpus 16 --build-cpus 12 --minutes 30 --timeout 600
```

Omit `--project-build` to use the ordinary dependency archives. Without
`--overlap-build` the verification job starts only after review as before.
The option leaves task ownership, model limits and repair policy unchanged.
After admission and reservation, generation can submit one additional
offline CPU allocation while the API clients run. Allow for both allocations
and any site jobs in the queue. The early job uses the usual verification
CPU limit and build floor. Its time limit starts when Slurm starts that job.

Only the pinned imports and project configuration enter Lake at this stage.
The seed threshold counts these modules, including the import root, before
any candidate is present. The worker builds in a private directory, with a
single Lake writer. `status` shows the `prepare` allocation and whether its
imports are ready. Review all generated files and use the usual
`verify "$id" --reviewed "$digest"` with any exclusions. A matching live
preparation returns `reused: true`. The same job number then appears for
`prepare` and `verify`. Count that allocation once. The worker verifies the
generation, digest and included file hashes before adding any candidates.
The statement checks, axiom checks, fresh kernel replay and Slurm receipt
checks are identical on both paths.

Once the imports are ready, the job waits at most 120 seconds for review,
reserving the last minute of its allocation for checks when possible. A
generation with no candidates ends the wait early. A job that closes without
approval produces no proof verdict. After Slurm confirms an unused preparation
or a terminal build failure, `verify` can submit the ordinary verification job
using the same generation. Check the original job if it is retiring or
unconfirmed. Never rerun translation for a build delay. After approval, use
the failed verification procedure below for a confirmed failure. If there are
no candidates, allow preparation to finish before `clean`.

### Follow several independent runs

Use `"$fg" queue` to check all unarchived runs or
`"$fg" queue "$id1" "$id2" "$id3"` to follow just your packets. The
command groups distinct Slurm allocations into accounting queries of up
to 128 jobs. One slow run need not hold up review of the other packets.
The view is read-only. It never prints candidate bodies or authorizes work.

| Group | Next step |
|---|---|
| `review` | Use `review RUN` to inspect the completed generation. Approve the chosen candidates separately for each run. |
| `result` | Run `result RUN` to check and record a finished verification or a generation with no candidate files. |
| `waiting` | Leave the pending or running allocation in place. |
| `inspect` | Look at `status RUN`, the job log and Slurm accounting. A failure, missing receipt or unconfirmed allocation needs investigation. |
| `recorded` | An explicitly selected run already has matching archived and local records. |

Ready preparations appear first in `review`, with the shortest remaining
idle window first. `idle_remaining_s` is an estimate from the worker's
timestamps. Once the window closes, the ordinary verification path remains
available. Take the time needed to review every source.

The groups describe a snapshot. Each subsequent action checks its own
current evidence. For shared accounts keep the issue owner and budget
group of each run when planning further work.

### Reuse and recovery

The adapter keeps at most four dependency archives under the private
`imports` directory. Each request selects a slot by the lean4hpc dependency
key. Interleaving separate issues and short repair batches can reuse these
archives. When all slots are occupied the least recently requested slot is
reassigned. Only slot selection holds the routing lock. The backend always
checks the full key and archive integrity before reuse. Each batch still has
its own disposable Lake tree, and every candidate receives a fresh replay.
The verification receipt records the slot and whether the archive was used.
`--minutes` applies to each submitted stage,
including time waiting for the nested site jobs in generation. Check Slurm
accounting and the job log before treating a delayed job as terminal. Never
resubmit a pending or unconfirmed job. Each submission snapshots and hashes
its own worker files. The CLI checks the Slurm exit, CPU allocation, job name,
node, original request and logged receipt before recording results.

If a verification job fails before it can write a receipt, diagnose the
failed build and check the original candidates again. For a paper run only,
pin the reviewed fix to a full commit in the original project. Pass the
same review digest and the same exclusions to the verification command.

```sh
"$fg" verify "$id" --reviewed "$digest" --resume-failed-at "$commit"
```

The scheduler requires a confirmed terminal CPU failure and an unchanged
generation, candidate set and review. The commit must descend from the last
verification revision with identical Lean and package pins. Use the original
revision for a transient node failure. The failed order and allocation remain
in the history. The result records the original `revision`, the new
`verification_revision` and `failed_verifications`. No model runs again,
and the failed job contributes no translation or proof verdict. Check the
changed dependencies and replay the production declarations independently.
A pending job, an unknown state or a completed receipt prevents this operation.

To withhold a candidate use `verify --exclude TASK` with the reviewed digest
and at least one approved candidate. If a run produced no candidate sources,
use `result` directly. Preserve any material needed for repairs before cleaning.
Only a terminal unsuccessful task can be repaired. Submit a packet containing
just those tasks, keeping their binders, propositions, IDs, issue and budget
group. Add `--retry RUN` to repeat on the same route or `--handoff RUN` to
transfer failed Kimi work to Codex. Use the latest run for that task. A
handoff never changes the initial allocation. The scheduler stores whether
the complete prompt changed. For interrupted jobs, inspect all nested job
receipts before recovering. Ownership stays reserved on ambiguous failures.

In paper mode, record each result before proposing repairs. The default
`kimi-first` policy requires a sequential `--handoff RUN` after one failed
translation. The optional balanced comparison allows four translations on
the original route before transfer. A repair inherits the previous policy.
Use `--handoff RUN --policy kimi-first` to move a failed earlier comparison
to Codex immediately. This preserves the original assignment and records the
changed repair policy. A service failure or a timeout before an answer does not consume
a translation. Keep these attempts in the time, usage and call statistics.
Only GPT supplies proof corrections. A request for more guidance consumes
one translation. Retry Codex-owned tasks on Codex.

A Lean definition can omit section instances retained by a theorem. For that
specific mismatch, `reconcile RUN TASK -P FROZEN_PROJECT --request REQUEST`
requires an independent fresh job on the exact same candidate with the
section binders made explicit on the reference definition only. Run it
before cleanup. The original rejection is immutable. The linked evidence and
corrected outcome are shown separately. Other mismatches require review.

## Performance records

Each run has private scratch under `~/.local/state/formal-geyserkey/v1`.
`result` and `clean` store compact JSON under
`~/.local/share/formal-geyserkey/metrics/v1`. Cleanup checks the receipts and
the archived record before deleting this run's inputs, copied drivers,
candidate files, attempt files and diagnostics. It preserves receipts, the
assignment ledger, linked reference checks and other runs. The independent
site runner owns its own audit records. No secret, prompt text, provider
transcript or proof term belongs in a metrics export.

`stats` reads the durable records, distinguishes unrecorded runs, first
attempts, actual clients, task families, original owners and handoffs, and
rejects inconsistent repair chains. The optional CSV path must be new.
Use `--mode calibration` to examine commissioning separately.

The `batches` section counts each whole packet once and reports packets
split by block filters in `partial_skipped`. Latency and job peaks use the
`timed` packets with both stage timestamps. `median_preparation_s` includes
staging and building imports. `median_checks_s` covers the parallel source
checks. For reused allocations, `verification.submitted` is the original
preparation submission and `verification.reviewed_at` records approval.
`median_overlap_s` measures the intersection of the generation job's worker
interval with the preparation worker's start through import readiness.
`median_wait_for_review_s` measures time spent waiting after readiness.
These two medians cover reused allocations only. Use end-to-end latency
and throughput on comparable packets to evaluate a speed change.

Use `stats --from-block N --through-block M` for an inclusive range of
initial assignments and all their retries. By default the unfinished run
list covers the whole mode. When several studies share the queue, pass
`stats --run-list runs.txt` with one distinct 24-character lowercase hex
run ID per line. Include each initial run and every retry and handoff.
Only the listed archives are read. A missing archive, mode mismatch,
duplicate or broken predecessor chain fails the report. An optional block
interval narrows this selection. `selected_runs` counts archives before
the interval filter. The unfinished list is empty for an archive selection.
Check the expected number of distinct tasks and final verdicts separately
since a list can omit a whole task or its last attempt.

`by_call` includes transport failures and
`by_translation` skips calls without a translator response. For each of
rounds one through four, `conditional` divides successes by the number of
tasks reaching that round. `cumulative` divides all original-route successes
through that round by the original task count. Missing follow-up leaves the
point rate null and gives lower and upper bounds. Transferred successes
belong to the receiving route. These are observed sequential rates with
feedback. They do not assume independent samples.

## Commit attribution

Group accepted translations by their final client and keep GPT-written
infrastructure and mathematics separate. Use local, non-deliverable Git
author identities `GPT <gpt@formal-geyser.invalid>` and
`Kimi <kimi@formal-geyser.invalid>`. Mark each proof commit with an
`FG-Client` trailer (`codex`, `kimi`, or `codex-kimi`). A Kimi attempt
followed by a successful Codex takeover has GPT as author. Include the
declaration names and identify the takeover. Record only public mathematical
metadata in Git. For proof volume, count the final accepted bodies separately
from the GPT-authored statements, imports, documentation and discarded drafts.
Git line totals for complete declarations also include their headers.

Use the public [proof ledger](../../lean/blueprint/papers/translation_authors.tsv)
to reproduce these counts from the project root. Run the audit on a CPU
node for large ledgers. The full Git check requires the publishing history.

```sh
python3 tools/formal_geyser/authors.py --git
python3 tools/formal_geyser/authors.py --series more400 --git
```

The audited unit is a top-level theorem in the reviewed Analytic modules or
in the JAMS theory modules under `BMSZ.Theory.Paper.JAMS` or its `Family`
namespace. Each generated JAMS file has one named namespace. The audit
checks the full name against that namespace in the current source and,
with `--git`, in the publishing commit. A declaration with the same short
name in the other namespace cannot supply its credit.
Count nonblank physical lines of the accepted proof term, stripping line
comments and omitting lines containing only `by`. The hash retains comments
and indentation. Ambiguous declaration boundaries and block comments need
separate review. The legacy series is attributed from its publication record
without rewriting history. For later proofs the Git audit also checks the
author, client trailer, declaration name, introduction in the patch and
content at the named revision. When a module moves during integration, the
original commit must identify one Lean source in the same scope. Its full
theorem, including the statement, must match the current declaration exactly.
An ambiguous move fails the audit. Kimi totals combine both Kimi clients. A
successful repair belongs to the final author, and the first client stays
in the ledger. This measure covers accepted proof code and excludes the
mathematical plan, statement, infrastructure and unused drafts.

## Interpreting measurements

- Count distinct first assignments. Calculate first-pass rates only over
  those assignments. Group follow-up effort by initial owner when measuring
  recovery. Outcomes after extra hints do not estimate an independent
  head-to-head success probability.
- `generation_s` measures the observed client interval, including startup.
  The site timestamps have whole-second precision. `wall_s` spans dispatch
  to response and can include waiting for a nested job. `check_s` and
  `replay_s` measure the candidate check and module replay. `worker_s` is
  their sum with `wall_s`, excluding shared setup, human review, final
  integration and overlapping work on other goals. Use batch timing for
  build and staging costs. Overlap peaks report observation coverage.
- Input tokens include cache reads and writes. Use each counter once. A
  missing counter stays unknown. Report costs by currency and the number
  of measured records. `--prices` accepts optional CNY rates by model with
  `input`, `cached`, `write` and `output` fields per million tokens.
- Reference prices as checked on 2026-12-29 are in
  [measure.py](geyserkey/measure.py). [Kimi K3.2 Flash](https://www.kimi.com/resources/kimi-k3-2-flash-pricing)
  uses CNY 2, 0.04, 2 and 8 respectively at the default cache duration.
  [GPT-6.3 Astra](https://developers.openai.com/api/docs/models/gpt-6.3-astra)
  uses USD 8, 0.40, 10 and 40 for the observed short inputs.
  `uncached_reference` treats all input at regular rates.
  `read_adjusted_reference` discounts known reads and ignores write premiums.
  `list_estimate` requires the counters needed for all price differences.
  Subscription charges and credit consumption can differ from API list prices.

Run the offline suite on a CPU node from the project root with the pinned
environment and `python -I -B -m unittest discover -s tools/formal_geyser`.
The tests use temporary state, mock model events and scheduler receipts,
and the published historical preview.
