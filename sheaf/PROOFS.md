# Following a proof from a paper to Lean

Use [the project DAG](GRAPH.md) from a checked revision. The
[concordance](../lean/blueprint/papers/entries.tsv) gives the corrected
scope of each numbered entry. [Named arguments](dag/routes.tsv) connect
the written SHEAF steps to those entries and to specific groups in the
blueprint. [Selected theorems](dag/targets.tsv) have permanent native IDs.
For example, [CountingSelectionCount](dag/nodes/CountingSelectionCount.json)
and [HoweRealDuality](dag/nodes/HoweRealDuality.json) include the statement,
the written argument and the Lean command.

## Inspect a proof

Run from the repository root on a CPU node. Each line of output is a JSON
object. The commands only read the checkout.

~~~sh
python3 -B tools/sheaf/align.py check
python3 -B tools/sheaf/align.py show C-10.2 JAMSProposition315
python3 -B tools/sheaf/align.py show C-4.11 CountingLemma411 A-9.5
python3 -B tools/sheaf/align.py show thm:all_pairs@prop_10_2
python3 -B tools/sheaf/align.py show HoweCorrespondence HoweRealDuality
python3 -B tools/sheaf/align.py trace A-11.18 --depth 1 --code
python3 -B tools/sheaf/align.py trace DualPart.prop_10_2
~~~

* **show** accepts a numbered entry, a named step, a blueprint label, a
  selector or a fully qualified Reader name. A bare label keeps every
  member. A suffix after `@` must identify exactly one member. The
  `formal.nodes` list identifies the relevant declarations. The
  `declarations` field includes their code, originating passage, proof uses
  and replay batch. Add `--full` for the entire written dependency graph.
  For a [shared argument](dag/arguments.tsv), inspect `node.argument`
  for the named owner and the comparison. The numbered node itself
  contains the full written steps. The native draft uses one task
  for that statement even when both names are requested.
* **trace** follows project constants in elaborated Lean types and values.
  It also accepts a helper absent from the blueprint. Depth zero gives the
  direct bindings. Without a depth bound it visits every reachable project
  name once, even across generated cycles. A helper can have a checked
  batch and no independent written proof. For generated constants with no
  source span, follow the resolved module. External uses remain in the
  original Lean source and module imports.
* **check** verifies the library fingerprint, the selected code ranges and
  hashes, replay identities, named targets, dependency order and all
  selectors. This is a consistency check. Kernel replay and the comparison
  with the corrected mathematical claim have separate acceptance checks
  in the [ledger](../lean/blueprint/papers/VERIFICATION.md).

## What a link establishes

A **complete** link replaces the selected work item with its checked Lean
members in a bounded draft. A **component** identifies useful evidence
while leaving the original claim open. A **reference** is for reading.
The latter two kinds never authorize a proof or add an assumption.
A definition carries its own scope. The concordance retains its distinction
between a definition, a proved result and a conditional application.

* For JEMS C-10.2 inspect the maps to the special selection, the fixed
  signature equivalence and the two counting statements. C-2.27 also
  needs the representation comparison. C-2.22 has the primitive selections
  and power set, with the canonical quotient comparison still open.
* For JAMS A-3.15 inspect both symplectic and orthogonal inverses, including
  the corrected D interval and the extra signature and bit where needed.
  The quaternionic cases use their respective descent maps. A-11.18 and
  A-11.19 distinguish the correspondence from recovery of the signature.
* For Howe duality inspect the algebraic correspondence, multiplicity and
  simple head separately from real duality. Theorems for nonzero joint maps
  do not supply occurrence for a particular lift. The positive projection
  theorem needs a nonzero quotient and an invariant positive form.
  Nonvanishing, the cycle comparison and unitarity of a specified
  representation retain their hypotheses.

A Reader group may share one argument across many declarations. Each
member identifies its own command in the original module, with its section
variables, instances and hypotheses. Multiple passages for the same name
remain available. The first group in dependency order supplies its primary
written dependencies. The auxiliary constant graph preserves actual Lean
dependencies independently of that choice.

## Make a private native draft

Use [the XMU template at 859e03a](https://github.com/jiajunma/SHEAF/tree/859e03a219a3130de27bf1ed35357051e9636013/template).
The [release manifest](runtime.json) pins every file installed into a
draft. The adapter also recognizes the complete
[earlier release](https://github.com/jiajunma/SHEAF/tree/28301f08566c943d02a349da81c9e0cf21da0a4e/template)
and applies two compatibility edits in the private copy. It rejects mixed
installations. Pass the template directory to the draft command with
`--template` if the checkout is elsewhere.

The current release supports local replay references directly. It also
caches the Lean interface by file content when several nodes share an
owner. For this project the private queue permits up to 64 Kimi turns,
using eight CPU nodes for a full batch. This is an upper bound across
active work. The earlier release keeps its original dispatch settings.
Creating a draft schedules no Slurm job and sends no model request.

Choose a fresh absolute path outside the checkout and the template. On XMU
submit the command on the CPU partition with proxy variables unset.

~~~sh
python3 -B tools/sheaf/align.py draft "$NEW_DRAFT" C-10.2 A-3.15 HoweCorrespondence HoweRealDuality
~~~

The command initializes and synchronizes a private draft with the pinned
XMU tools. It leaves target review open and never dispatches a translation.
Inspect `coord/bmsz.json` for the requested IDs, their actual native
targets, read-only declarations, writers and content hashes.

| Private file | Contents |
|---|---|
| `dag/nodes/*.json` | Bounded native tasks with the Lean commands of reused members |
| `dag/written.jsonl` | Original written arguments for the requested roots before substitution |
| `dag/routes.jsonl` | Full set of numbered entries, named steps and links |
| `dag/blueprint.jsonl` | All Reader groups, statements, proofs and separate statement and proof dependencies |
| `dag/implementation.jsonl.gz` | Resolved project constants, type and value references, source locations, hashes and available replay batches |
| `lean/` | Original project library, root import, toolchain and Lake pins |

Only the bounded native node directory is scheduled. Keep generated drafts,
receipts and build trees private.

## Update after a checked Lean change

First rebuild the [elaborated index](LIBRARY.md) and record the affected
replays. On the same offline CPU allocation, in the built `lean/` tree,
run the range exporter with a fresh absolute output path. From the project
root, rebuild and review the bindings and selected records in fresh folders.

~~~sh
(cd lean && SHEAF_RANGES="$NEW_RANGES" lake env lean ../tools/sheaf/Ranges.lean)
python3 -B tools/sheaf/spans.py "$NEW_RANGES" "$NEW_BINDINGS" --history "$FULL_CHECKOUT"
~~~

Compare the new binding files with those in `sheaf/dag/` and integrate
them together. Then regenerate the selected records, compare them against
the corresponding files in `sheaf/dag/nodes/` and review any changes.

~~~sh
python3 -B tools/sheaf/align.py keys "$NEW_KEYS"
python3 -B tools/sheaf/align.py check
python3 -B -m unittest discover -s tools/sheaf
~~~

The [range exporter](../tools/sheaf/Ranges.lean) records one-based lines,
zero-based Unicode columns and exclusive endpoints. Constructors and
fields can share their parent command while retaining separate selection
positions. Keep the full Git history available for matching source,
transitive imports, specifications and build pins to the recorded revision.
