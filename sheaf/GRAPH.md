# Reviewed SHEAF nodes

[Inspect the written argument and Lean code for a target](PROOFS.md)

[Migration #815](https://github.com/jiajunma/unipotentrepn/issues/815) ·
[Validator](../tools/sheaf/graph.py) · [Examples and negative tests](../tools/sheaf/test_graph.py)

## Identities and edges

Keep numbered paper IDs, companion and comparison IDs, blueprint labels,
historical workspace IDs and fully qualified Lean names in separate indexes.
A reading link locates a passage. Work prerequisites order issues. A route
identifies one argument for a claim. None of these relations adds a proof
edge. A mathematical DAG selects one route and lists the hypotheses that
remain in force along it. Keep other routes in the source index. Share a
definition only after comparing conventions, actions and parameters.

Use one reviewed JSON object per handwritten step or selected theorem in
`sheaf/dag/nodes/ID.json`. The loader also materializes every numbered
entry and Reader declaration from the checked concordance and bindings.
Keep IDs stable across corrections. Use Git history for revisions. Retain
superseded nodes outside active closures. The immutable
[imports](migration/README.md) supply source material and a link via
`bmsz.origin_id`. They cannot silently authorize another attempt.

| Field | Meaning |
|---|---|
| id, kind | A unique short ASCII ID and either definition or statement |
| source, statement | The document and location, then the mathematical claim in words with objects, ranges and hypotheses |
| stmt_deps | Distinct IDs needed to express the claim |
| proof_deps | Union of the uses in the selected proof |
| proof, proof_origin | Ordered steps with text, uses and an elementary boolean, plus the source or author of the argument |
| mathlib_searches | Tool, ISO date, pinned revision and a result list of queries with counts or outcomes |
| mathlib_match | Only for a Mathlib leaf, the declaration and a comparison on the correct objects |
| lean | The module, name and statement, plus the complete code, declaration kind and source range for Reader members |
| argument | Named owner of the same written claim, scope comparison and paper references |
| formal | Evidence selectors, the resolved members, the scope comparison and its level |
| target | A selected statement, evaluated again for the requested native draft |
| bmsz | Scope, issue number, mode, hypotheses, local sources and corrections, optional route and context |

A step with no uses explains its elementary argument in the text. A step
with uses lists every dependency and sets elementary to false. A Reader
member always retains the hypotheses in the Lean module, even if the list
of additional written hypotheses is empty. A local
source or correction is a repository-relative path, optionally followed by
a fragment. Each draft pins the containing files. Use the edition specified
in the [paper guide](../papers/README.md). The checker validates structure.
A reviewer checks the mathematics, including every cited hypothesis.

## One written proof under two names

[Reviewed matches](dag/arguments.tsv) identify a corrected numbered
statement with a named written argument. For example, C-4.11 and
CountingLemma411 present the same Casian map and proof. Review the
hypotheses and compare the application in the cited edition before
adding a row. The digest covers the named ID, kind, statement,
statement dependencies, scope and hypotheses. Recompute it with
`graph.claim_digest` only after reviewing any change to these data.

The linked graph materializes the entire proof and its dependencies
under both names. A numbered definition or hypothesis needs its own
record. A change of hypotheses or a further deduction also needs its
own record. The validator rejects different written bodies, chained
identifications and substitutions for completed routes.
`graph.endpoints` concerns formal evidence only. `graph.native_ids`
also chooses a single writer for identical written arguments. The
draft retains the requested names and the original evidence levels.

## Modes and bounded drafts

* **seed** opens stage 1 only. It has no proof. A definition without any
  named notions remains a seed until the definition itself is written or
  its dependencies are identified.
* **split** records the searches and the complete written argument or the
  notions defining an object. The usual SHEAF statement checks still apply.
* **mathlib** records a reviewed exact match or specialization. Document
  that specialization and use no project dependency.
* **route** represents a numbered entry with a complete comparison and
  checked Lean members. The original scope stays attached to the entry.
* **reuse** identifies a checked declaration with explicit evidence and a
  review of its scope. A boundary with no steps refers to the existing Lean
  proof. A re-expanded proof must satisfy the same step checks. Reusing a
  declaration preserves its assumptions and does not certify any paper result.

To rebuild, start at a checked revision. Load the reviewed files with
`graph.load()`, call `graph.project(nodes, targets)` with the bounded target IDs
and keep the returned source hashes. Use a fresh private copy of the pinned
Lean project with a separate Lake build directory. Initialize an XMU draft
and use `graph.write_dag(draft / 'dag/nodes', projected)` in its empty node
directory. Run SHEAF sync on a CPU allocation. Inspect the generated tasks
and review the exact target statements and definition closure before any
confirmation. Discard a failed draft only after preserving work and receipts.
A new draft never resets attribution or retries.
