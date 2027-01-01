# Library and evidence

[Inspect the written argument and Lean code for a target](PROOFS.md)

[Declaration index](library/index.json) · [Producer](../tools/sheaf/Inventory.lean) · [Join](../tools/sheaf/library.py) · [Verification rules](../lean/blueprint/papers/VERIFICATION.md#reusing-evidence)

## Scope

The public index stores all occurrences of project declarations from the
elaborated root, including private and generated constants. It records the
module in which a declaration occurs and the owner that Lean resolves for
each name. A generated name can occur in more than one module. Keep each
occurrence, including the references in its type and in its value. Use the
resolved owner to follow references. Require a separate comparison before
reusing any ambiguous declaration. Six generated names resolve to Mathlib
across seven project occurrences. These remain in the occurrence list only.
Generated constants can lack source ranges. A module with no declarations still belongs to the root audit.

The file `declarations.jsonl.gz` is a stream of arrays ordered by name and
module. The fields are name, module, kind, instance flag, optional source
line, type references, value references, resolved owner and optional projection source.
Instance flags use the module’s global and scoped registrations. The empty owner
means the current module. References are zero-based positions in the sorted
list of distinct names in that file. Persist the module and declaration as
an identity. Offsets belong only to one build of the index.

The [replay table](../lean/blueprint/papers/replays.tsv) owns the evidence.
The [ledger](../lean/blueprint/papers/VERIFICATION.md) supplies its revisions.
Keep the requested kind, actual kind, separate statement and specification
owner, projection, type digest and axioms for each batch. The reader links
a name to a source location. The author tables attribute submitted work.
None of those observations alone decides the scope of a paper result.

When a declaration moves, compare the new owner and its transitive imports.
When it disappears, keep the old record with its old revision. The index
calls these historical names retired. This does not assert that a renamed
replacement exists. A changed type hash, missing receipt or changed project
pin requires the review described in the ledger. For a confirmed unchanged
batch use `Replay.lean pending` with the affected owners and specifications.
A final check of a changed target requires fresh kernel evidence.

## Import and evidence checks

The companion file `imports.jsonl.gz` stores the module name and its
ordered direct project imports from the compiled environment. A file with
no declarations can still change the environment of an entire chapter.
Check that every source appears exactly once and is reachable from the
root. Follow the module imports when comparing builds. Follow references
in terms when reading the use of a particular theorem.

On a CPU allocation in a stable project checkout with the complete Git
history, run `python3 -B tools/sheaf/evidence.py --out NEW_FILE`. To inspect
a selection, pass `--batch ID` or `--name QUALIFIED_NAME`. Use the full
report for coverage or to check competing records for the same declaration.
For an exported tree use `--history PATH` to point to a local Git checkout.

The [comparison](../tools/sheaf/evidence.py) checks historical identities
against the index. It resolves each candidate revision, compares the actual
bytes of the toolchain, Lake configuration, manifest, owning source and all
its project imports, and includes the separate statement owner. The local
comparison reads the working tree with Git filters disabled. A local edit
requires regenerating the index before this check. Missing history, ambiguous
owners, changed module, kind, instance, projection, specification source,
pin or import and inconsistent type digests require review. Keep the original
record even if its source no longer exists.

“Matching inputs” is a candidate for review. Also verify the build options,
statement specification, intended model and applicable paper corrections
before including a batch in the reviewed input to `Replay.lean pending`.
A missing row says nothing about the truth of a declaration. Generated
constants and helper definitions are part of the library audit even when
they have never had an individual replay target.

## First comparison after the Mathlib upgrade

The [checked library](https://github.com/jiajunma/unipotentrepn/tree/98e3124a5f)
and [ledger](https://github.com/jiajunma/unipotentrepn/tree/9c837ac5b1)
give the baseline for [M07](https://github.com/jiajunma/unipotentrepn/issues/818).
XMU export 4927833 and join 4929176 covered 15,250 modules, 37,522
direct imports and 160,445 occurrences. Job 4929530 compared all 163,415
replay rows in 1,081 batches.

| Disposition | Rows |
| --- | ---: |
| Matching inputs for review | 89,445 |
| Different build settings | 73,020 |
| Former owner | 118 |
| Retired name | 826 |
| Multiple owners | 6 |

The six ambiguous rows concern three generated theorems in M830U and
M438C or M438E. Each occurs in two modules. The latest replay names the
resolved owner in each case, but the comparison deliberately withholds
automatic reuse. The [Mathlib upgrade](migration/mathlib438.md) includes
those three in its 89,448 fresh checks. Another 70,383 current declarations
have no individual replay record at this revision. This includes generated
constants and does not measure the number of unfinished paper proofs.

## Former reader names

The [reading changes](migration/reader-changes.tsv) cover the names removed
from the rebuilt reader between [the pre-removal library](https://github.com/jiajunma/unipotentrepn/tree/ef755949c)
and the retirement of the old registry. The 224 names occurred at 227
locations. All original labels survive. Follow the labels for the current
statement and proof. The suggested names are useful places to read.
A replacement in the same chapter need not prove the old statement.

* The namespace change preserves independent arguments. The dense witness
  entries instead direct the reader to a proof from bounds and to the
  application of the witness.
* The [field table](migration/inputs.tsv) distinguishes conditional predicates
  from the two specializations. Obsolete registration and scope adapters
  can have only a chapter link. The wall and endpoint entries point to
  more precise tests.
* For scalar lengths read the direct length bound or the argument from
  the edges before the corresponding application theorem. Keep the
  remaining character, germ and action hypotheses of that application.

## Rebuild on XMU

1. Freeze the clean project and the exporter together. Run strict coverage,
   the offline root build, `blueprint/Audit.lean` and `blueprint/Reader.lean`
   on a CPU allocation in `lean/`. Use the same checked inputs throughout.
2. In that directory set `SHEAF_INVENTORY` to a new private path. Run
   `lake env lean ../tools/sheaf/Inventory.lean`. Retain both the raw export and
   its adjacent `INVENTORY.imports` file. Keep the generated
   `../docs/blueprint/find/lean_decls.json` from that reader run for the join.
3. From the project root on a CPU node run
   `python3 -B tools/sheaf/library.py --pack INVENTORY READER --index NEW_DIR --exceptions NEW_FILE`.
   Compare the exceptions and totals against the previously checked scope.
   Review the exact diff, then replace the three files in `sheaf/library/`
   and run `python3 -B tools/sheaf/library.py` again from the checked tree.
   The command checks the exporter, source and pin fingerprints.
4. Keep raw exports, private paths, caches, draft statements and worker
   receipts outside Git. The index is a compact public view of the Lean
   source dependency graph. It contains no worker outputs or credentials.
