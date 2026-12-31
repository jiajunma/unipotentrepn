# Associated-cycle proof routes

[Source records](sources/cycles.jsonl) · [Reader](../tools/sheaf/cycles.py) · [Mathematical guide](../lean/blueprint/papers/ac/guide.md) · [Lean evidence](LIBRARY.md)

## Following an argument

In a checkout, run `python3 -B tools/sheaf/cycles.py CFM3` to read the
statement scope and full written argument, followed by its historical
declarations and review needs. The reader resolves the Markdown heading,
computes the digest of the current passage and lists exact citations by
reviewed SHEAF nodes. A node can concern only part of the passage. Use
`python3 -B tools/sheaf/cycles.py` for the inventory, including citations
that need a separate reading. Follow the [XMU rules](../AGENTS.md#xmu-execution)
for substantial validation.

[CFM3](../lean/blueprint/papers/ac/compact-fibres.md#cfm3-lifting-values-on-the-full-cover)
uses the evaluation equivalence on the full cover. In the archived proof
DAG its proof depends on `CovariantFibreEquiv`, whose Lean owner is
[the compact fibre comparison](../lean/CombUnipotent/LeviExtension/CovariantFibreEquiv.lean).
The companion also records the compact averaging and the individual
steps of the lifting argument. Keep both resolutions of the proof.
CFM4 uses CFM4fibre to descend the total matrix differences.
CFM5 needs CFM4, the signed path, the associated-cycle reading and
specialization. The calculation of a punctured fibre alone cannot
establish the total local length at zero.

[CS1–CS3](../lean/blueprint/papers/ac/central-parts.md) explain how to
split a representation on the cover and recombine two known rank readings.
The geometric values on the summands remain separate obligations. Compare
[the two applications](../lean/blueprint/papers/ac/induction-proof.md#exact-target)
before using a rank calculation for the genuine summand.

## Records and views

The source records preserve the original order and all incoming dependencies
of the [companion](../lean/blueprint/papers/ac/nodes.tsv) and the
[graded comparisons](../lean/blueprint/papers/ac_steps.tsv). Store the route
kind, issue numbers, paper references and scope with each step. Comparison
records also keep their status and exact declaration names. Several steps
can use one section. The Markdown chapters remain the source of the proofs.
Keep alternative arguments, induction steps and reductions available when
selecting one route for a target. An edge in this index identifies a
written dependency. Review the statement and proof edges separately
before using it in the [mathematical DAG](GRAPH.md).

Edit the source records, then run `python3 -B tools/sheaf/cycles.py --write`
to regenerate the two TSV views. Review both diffs. The reader checks
recovery of every field and rejects stale views, cycles, duplicate entries
and unresolved references. Run the companion checker and SHEAF tests
after editing. The historical import is immutable. The Counting source
`C-9.4` and the insertion step `I1` occupy separate source locations,
including when an earlier workspace used the same short label.

A historical record without a written proof, an explained step or a
published Lean declaration retains that review need. A later publication
can supply evidence without changing the historical record. Follow
[the verification ledger](../lean/blueprint/papers/VERIFICATION.md)
to check the current hypotheses, owners and replay scope.
