# SHEAF proof production

[Inspect the written argument and Lean code for a target](PROOFS.md)

The [paper index](../lean/blueprint/papers/entries.tsv) records the scope of
each application. The [verification ledger](../lean/blueprint/papers/VERIFICATION.md)
identifies the source revision and fresh workers. Each row of the
[proof table](../lean/blueprint/papers/sheaf_authors.tsv) identifies the proof
translator, the published proof body and its revision. The
[role table](roles.tsv) separates statements and proofs.

## Reading a role record

Use the batch, owner module, full declaration, role and goal digest together.
One role can have several digests across workspaces. A superseded digest
still counts toward the limit for an unchanged mathematical goal. Each
counted attempt represents a delivered translation. A rejected statement,
an invalid reply or a failed proof counts once. Service failures, dry runs,
missing dependencies and repeated compilation consume no attempts. The
service column records outages separately. A Codex interface selected for
a key theorem has no Kimi statement request and therefore no digest.
Definitions and registrations are tracked by the library and replay tables.
Keep the private receipts, intermediate candidates and client prompts on XMU.

The role table consolidates earlier attempts for the proofs it covers.
Avoid adding the same requests again from the [historical inventory](migration/README.md).
Review each failure before a retry. A successful body ends translation
for that role. After a fourth failure the next step is a review of the
statement and all four translations.

## An exhausted proof in the generated span argument

In controller 4942367, the key statement `JGenerateCorestrict` in
[#867](https://github.com/jiajunma/unipotentrepn/issues/867) received
four Kimi proof deliveries. The proof goal digest was
`9b2c93030e6e9a64e3aa96f0c6384c968d767f4e5f30c5402f0539aa48a5acf2`.

| Attempt | Slurm job | Outcome |
|---|---|---:|---|
| 1 | 4942394 | compile_failed |
| 2 | 4942408 | compile_failed |
| 3 | 4942426 | compile_failed |
| 4 | 4942431 | compile_failed |

The review found an elaboration problem with the explicit representation
arguments of the pointwise intertwining equation. No original delivery
passed review job 4942462 and no fifth proof was requested. The project's
[proof guidance](../tools/sheaf/kimi_guidance.py) now specifies the argument
order. The four attempts remain charged to this role and goal. They have no
entry in the verified proof table.

The [replacement argument](../lean/blueprint/papers/joseph/post-range.md)
identifies the entire image of postcomposition by an arbitrary injective
intertwiner. A linear left inverse gives the factor and cancellation proves
equivariance. Controller 4942558 proved these two facts and the image
criterion, then applied the criterion to inclusions. K861A records the
resulting checked declarations.

## The scalar projection on a simple target

In controller 4943052, [#870](https://github.com/jiajunma/unipotentrepn/issues/870)
included a separate statement of nonzero dimension for a simple representation.
Kimi supplied the statement of `JProjectDimension` in job 4943076. The proof
goal digest was
`955147df72064b1fb45f4d4e3b6e2e0c8dbdae84ad8441b870051624c8e2898c`.

| Proof attempt | Slurm job | Result |
|---|---|---|
| 1 | 4943090 | Instance search for nontriviality of the module failed |
| 2 | 4943110 | The nontriviality of the lattice did not supply the module instance |
| 3 | 4943132 | The lattice witness did not give distinct vectors |
| 4 | 4943157 | Instance search for nontriviality of the module failed |

The statement is true. In the pinned Mathlib,
`IsSimpleModule.nontrivial R M` takes explicit arguments for the ring
and the module. Neither of the supported declaration adjustments applies.
The proof role remains exhausted. No fifth translation was requested.
The [guidance](../tools/sheaf/kimi_guidance.py) records this argument order
and the spelling of pullbacks used in the four key statements checked by
4943105.

The [normalized trace calculation](../lean/blueprint/papers/joseph/coset-projector.md)
recovers a scalar endomorphism in every finite dimension, including zero.
Controller 4943191 applied this calculation after Schur's lemma and retained
the original projection identity. The separate failed lemma contributes no
verified declaration.

## Continuity and the real trace of the peak

In 4943367 Kimi supplied two ordinary statements in job 4943396 for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809). Each
statement passed. Both proof roles reached their limit. Their receipts
and per-role counts remain unchanged.

| Attempt | UFPeakContinuous | UFPeakReal |
|---|---|---|
| 1 | 4943402 used an obsolete sum lemma | 4943402 put the two squared norms together in `change` |
| 2 | 4943411 used obsolete finite-sum syntax | 4943413 left a scalar equality after simplification |
| 3 | 4943421 used the same obsolete name | 4943423 repeated the first ordering |
| 4 | 4943428 looked for a missing projection of `Continuous` | 4943432 still had the two ones separated |

The proof goal digests were
`3d98abdc5062164be1d26954a43d258c68c2bbe4c3862c72d150635222270f91`
and
`ca0c7f9f8f31a12b060fe6fa5bc68a3e879f03ec9b523cb5a0faf645ec17deef`,
respectively. The [written calculation](../lean/blueprint/papers/lifts/trace-peak.md)
holds. Neither supported hint for an unchanged delivery resolves these
errors. We retired both proof requests after four attempts. The
[project guidance](../tools/sheaf/kimi_guidance.py) gives the current
`continuous_finsetSum` spelling, the order of terms in `norm_add_sq`
and the need for scalar arithmetic.

Controller 4943594 preserved the 53 accepted modules. Kimi gave two
general results for finite families. Job 4943802 proved continuity
for arbitrary continuous maps on a parameter space. Job 4943803
proved the expansion for any two families of vectors. The first
uses no group action and the second needs no normalization.
The two previously unsent applications kept their original
statements. The trace and cover results passed in 4943819 and
4943815. K864C contains the general results and their applications.
Neither exhausted declaration is imported.

## The real trace and the measurable compact product

Controller 4943998 delivered all five remaining statements about the
generated section. Two independent auxiliary proof goals stopped
after four deliveries each. Their statements, proofs, diagnostics
and receipts remain in the original ledger.

| Attempt | UFMatrixReal | InducedHaarOrbit |
|---|---|---|
| 1 | 4944053 left a product inside a real cast | 4944064 lacked joint measurability of multiplication |
| 2 | 4944061 tried to rewrite the cast by reflexivity | 4944097 introduced the Borel space on the flag space |
| 3 | 4944071 still had a product inside the cast | 4944123 changed the order of the local definitions |
| 4 | 4944096 applied congruence to incompatible expressions | 4944130 supplied the Borel structure on the subgroup |

For [#809](https://github.com/jiajunma/unipotentrepn/issues/809),
the Kimi statement from 4944050 passed. The proof goal digest was
`355d6631ee40e95b8da0640fb68418c787de2a8a92fa70ccb04432d115cc55de`.
The prompt had abbreviated the right hand side of `Complex.add_conj`
incorrectly. The pinned lemma embeds the entire real product. The
cast has to distribute before scalar normalization.

For [#689](https://github.com/jiajunma/unipotentrepn/issues/689),
the selected key statement had proof goal digest
`981d09b2931524fae896a0cd5b35fe332433bb4a9f8d500e34afd6185cedc7c5`.
The proof needs joint measurability of multiplication on the compact
subgroup with the product measurable structure. The Borel assumptions
of this auxiliary statement alone did not supply it. The actual
Haar application already has second countability of the ambient
group, inherited by the subgroup.

Neither failure admits a supported recheck preserving proof bytes.
After reviewing all eight attempts we retired both requests. Guard
4944133 kept 133 checked modules, every prior receipt and the two
pending application statements. Controller 4944138 used the
[direct sum with the conjugate](../lean/blueprint/papers/lifts/matrix-test.md)
and a scalar identity in 4944163. The peak and inverse test passed
in 4944165 and 4944179. The [closed slice argument](../lean/blueprint/papers/parabolic/haar-slice.md)
used the actual flag and measures directly. Job 4944180 supplied the
subgroup topology through the underlying subtype. The normalized
decomposition passed in 4944190. The two retired declarations stay
outside the library. The [guidance](../tools/sheaf/kimi_guidance.py)
now covers these casts, subgroup instances and evaluation of applied
functions before rewriting. Job 4944192 passed 27 regression tests.

## Group inverses in the defining height

The compact invariance and product estimates use inversion in the group
*before* application of the matrix representation. With the matrix
namespace open, Lean could also resolve the short name to a theorem about
matrix inverses. No assumption about a matrix inverse is needed at that
step. The reviewed arguments in [the height comparison](../lean/blueprint/papers/lifts/matrix-height.md)
use $(gh)^{-1}=h^{-1}g^{-1}$.

Controller 4944592 stopped the product proof after one complete reply.
In 4944659 the ambiguity persisted with a larger heartbeat limit.
The right invariance proof had reached four compile failures, in jobs
4944636, 4944639, 4944653 and 4944667. Review of all four, the signatures
and the written argument identified the same ambiguous name. The first
reply was sufficient. The other three remain in the original ledger.

| Node | Role | Original job | Kimi request | Total deliveries |
| --- | --- | --- | --- | --- |
| UFHSMul | proof | 4944616 | `f2904089234dee2748fee82d` | 1 |
| UFHSRight | proof | 4944636 | `602d858a4c11fbe6c09c66b9` | 4 |

In each file the only adjustment is a local notation after the imports
resolving `mul_inv_rev` to `_root_.mul_inv_rev`. The theorem statement
and proof retain their exact bytes. Removing the notation and its added
newline recovers the original candidate. The two SHA-256 pairs are

| Node | Original file | Checked file |
| --- | --- | --- |
| UFHSMul | `4f3e786a8f5fb54e723969c23a073e2bc1340a568bb2b4967f4dae6b87846c29` | `1d94f3469d1bceff1a1bab8163891a00ad07543b60cb09d7b6669c2e94cfe7ad` |
| UFHSRight | `3ea6f720d6727e8d2103960573fd18537be56e81b2ab615b80f8c79e134b5411` | `76144a11229f73879e6fd26eb2032f742c688a08e6dd1b507f2adf3743ce56d6` |

The isolated check 4944688 and audit 4944722 preceded the read-only
SHEAF run 4944768. Controller 4944793 rechecked both requests and
scheduled only the downstream left invariance and test nodes. The first
left invariance attempt received a diagnostic about the two namespaces.
Its second reply used the qualified group lemma. The new guidance is
in [SHEAF 1fd9a0aa](https://github.com/jiajunma/SHEAF/commit/1fd9a0aaa69aace425ae303a02e7d562cfe2afb3)
and [the consumer pin](https://github.com/jiajunma/unipotentrepn/commit/c0dd4369c1d1e3274318a2ae01be1e78a43de5dc).

Accounting check 4944847 included ancestor 4944324, the initial
controller and the recovery. For UFHSMul it required a single submission,
a single model reply and the matching fresh compiler event on that
request. These last two records both carry the event name `candidate`.
The full history has 224 distinct calls in 122 Kimi jobs. No receipt or
attempt count was changed.

## Extending an individual matrix column

Controller 4944882 stopped three proof tasks for [#872](https://github.com/jiajunma/unipotentrepn/issues/872)
after four deliveries per proof. The review covered the three statements,
their written arguments, every candidate, compiler output and delivery
receipt. The table records the failed applications of
`MonoidAlgebra.induction_on`. The supplied arguments did not determine its
dependent motive. Its name is `motive`.

| Proof attempt | JRowAlgebra | JRowLeft | JRowExtend |
|---|---|---|---|
| 1 | 4944891 missing motive | 4944920 missing motive | 4944942 missing motive |
| 2 | 4944897 missing motive | 4944929 missing motive | 4944953 invalid `p` |
| 3 | 4944938 missing motive | 4944946 invalid `P` | 4944963 invalid `P` |
| 4 | 4944952 missing motive | 4944957 missing motive | 4944966 missing motive |

A local name resolution could not supply the missing argument. Audit
4945001 archived these twelve proof deliveries together with the
successful ordinary statement of JRowLeft. All thirteen records remain
in the attribution history. The pre-resume ledger SHA-256 was
`184a06eb4509b482658e80f9ab1bf711b288aa22b6ce80492cc8d923499242d8`.
No retired proof received a fifth delivery.

The revised written proof uses
`Representation.IntertwiningMap.equivLinearMapAsModule` at the two
intertwiner applications. The image of the standard basis now computes
the range directly via `Submodule.map_span`. For the remaining extension
we proved the simultaneous left and right multiplication equation
JRowSandwich on pairs of basis vectors, then extended in both variables.
Specializing one multiplier to the unit gives the product formula.
The supported-column argument uses the range computation. These changes
affected five waiting tasks without deliveries. The guidance now explains
both induction syntax and the explicit motive.

Plan 4945029 retained 58 checked nodes, including all 16 AC and 25
unitarity nodes. On controller 4945035 the first joint proof (4945067)
left a composition equality. The second (4945074) passed. The controller
continued through the section of the desired column without reopening
the retired tasks.

Across both controllers there were 84 distinct jobs carrying 133 distinct
Kimi requests. The live module ledger counts 73 proof deliveries and
47 ordinary statements. The difference is exactly the thirteen archived
deliveries. Export 4945152 counted 73 jobs with a retained request,
including two mixed batches with one retired member each.


## Restriction to the supported quotient

The [supported restriction](../lean/blueprint/papers/joseph/supported-quotient.md)
for [#874](https://github.com/jiajunma/unipotentrepn/issues/874) used
controllers 4945446 and 4945630. The first completed 71 nodes, including
all 26 AC nodes and 22 unitarity nodes. Two auxiliary proofs reached the
four-delivery limit. The review covered their statements, the full
written argument, each candidate and compiler log and the original
delivery records.

| Attempt | JQuotSplit | JQuotSpan |
|---|---|---|
| 1 | 4945500 residual equation | 4945551 invalid unfold syntax |
| 2 | 4945518 residual equation | 4945560 bare eliminator |
| 3 | 4945540 residual equation | 4945567 bare eliminator |
| 4 | 4945549 residual equation | 4945590 invalid argument name |

In the first column, `abel` did not close the sum with the two
projections of the chosen pair. In the second column,
`Submodule.iSup_induction` requires the family as its first explicit
argument and the predicate as `motive`. The attempted argument `s`
does not exist. Neither error fits the recorded unchanged-source
rechecks. Both nodes remain exhausted. The project guidance covers
the eliminator arguments and cancellation after reducing projections.

The revised [argument](../lean/blueprint/papers/joseph/supported-quotient.md)
tests an arbitrary subspace predicate on every summand in both directions,
using the least upper bound property. This supplies the original application
`supported_map_factor` directly on the subtype. The original quotient
statement uses the verified residual and uniqueness lemmas on quotient
classes. Commuting the two summands reduces the reconstruction to
subtraction followed by addition.

Job 4945628 checked the eight archived deliveries, the prior job history,
the absence of requests for all seven waiting targets and the unchanged
ledger. Only two waiting proofs changed dependencies. The statements
were preserved. Plan 4945629 led to 11 first deliveries across eight
targets, including the new general criterion and the seven descendants.
The last was `supported_quotient_section` in job 4945684.

The two controllers used 98 Kimi jobs for 144 requests. Export 4945690
verified 91 proof deliveries and 45 ordinary statement deliveries for
the surviving modules. Seven jobs only carried retired proofs. Job 4945500
also carried the retained JQuotRealize task. The eight failed proofs
remain recorded separately from the verified declarations.

## The Verma action and the moving flag

Controller 4945709 extended 79 verified parents. At the review boundary
it had checked 170 modules, including all 28 new unitarity modules.
The [Verma comparison](../lean/blueprint/papers/joseph/verma-action.md)
for [#875](https://github.com/jiajunma/unipotentrepn/issues/875)
and the [moving projection](../lean/blueprint/papers/parabolic/projector-flag.md)
for [#689](https://github.com/jiajunma/unipotentrepn/issues/689)
each had one exhausted auxiliary. Ten descendants were waiting.

| Proof attempt | `JVermaAlgebra` | `InducedPlaneInverseField` |
| --- | --- | --- |
| 1 | 4945785 explicit induction motive | 4945794 partial multiplication |
| 2 | 4945809 explicit induction motive | 4945801 partial multiplication |
| 3 | 4945820 explicit induction motive | 4945812 wrong Gram index |
| 4 | 4945836 explicit induction motive | 4945827 partial multiplication |

The induction tactic already supplied its motive. In the inverse problem
both Gram factors vary and the square index is the column type. Review of
the statements, written proofs, deliveries and Lean diagnostics found
no supported recheck of the original bytes. Job 4945890 verified the
history and archived both roles, including the ordinary statement from
4945783. Both proof counts remain four. The recovery preserved the ten
application statements and all verified parents.

Plan 4945892 led to controller 4945895. The homogeneous inclusion
intertwines the algebra action by the module map on the subrepresentation
(4945916). The projection proof applies `ContinuousAt.comp_of_eq` to
the whole Gram function (4945919). These were the first proof requests
for the original applications. Both passed. The compactness argument
needed continuity before surjectivity and passed on its second delivery
(4945940). Earlier, `JPowerImage` passed at its fourth attempt (4945770)
by reducing the applied lambda before rewriting the range witness.

The two controllers used 130 Kimi jobs for 177 requests. Export 4945945
and the K871 attribution audit separate 103 proof and 65 ordinary
statement deliveries for the 101 new modules from nine deliveries on
the retired auxiliaries. The other 79 modules have their K870 records.

## The first operator and the three matrix levels

Plan 4946006 led to controller 4946010. It retained 180 verified parents
and verified 80 more modules. Counting [#876](https://github.com/jiajunma/unipotentrepn/issues/876)
completed the first degree test and the projected column on supported
rows. The [compact peak](../lean/blueprint/papers/lifts/column-mass.md)
for [#809](https://github.com/jiajunma/unipotentrepn/issues/809) has a
common positive mass. In [#689](https://github.com/jiajunma/unipotentrepn/issues/689)
the [graded chart](../lean/blueprint/papers/parabolic/three-grades.md)
has a checked product. `InducedGradeMultiply` passed on delivery four
in 4946126. The proof of the measure application remains open.

| Proof attempt | `InducedGradeField` | `InducedGradeTranslation` |
| --- | --- | --- |
| 1 | 4946033 | 4946165 |
| 2 | 4946055 | 4946167 |
| 3 | 4946068 | 4946170 |
| 4 | 4946080 | 4946173 |

The first four calls left the real scalar in `continuous_const.smul`
undetermined. The third also had an uncurry mismatch. Review of
the statement, written argument and logs showed that each side only
needs a fixed section. Job 4946151 archived the failed joint continuity
step and checked the unchanged 260 parents. Under plan 4946154,
controller 4946156 requested the previously unattempted application.
The sections elaborated using `.const_smul ((2 : ℝ)⁻¹)`.

All four application proofs lacked `MeasurableAdd₂` on Borel matrix
subspaces. Finite matrices have the topology of a finite product of
finite products of complex lines. Second countability passes to the
subspaces. Installing that fact explicitly supplies measurable addition.
Job 4946178 checked only the first delivery with a local
`implicit_reducible` hint on `_root_.Matrix`. It failed with the same
missing instances. Neither goal was sent for another translation.
Both proof counts remain four. The guidance tests in 4946202 cover
the matrix topology, fixed real scalars, pointwise scaling of operators
and group algebra basis order.

A follow-up probe in 4946250 showed that inference on the submodule
itself can stall even after installing the ambient topology instance.
The successful 4946290 delivery uses `inferInstanceAs` on the underlying
set. Regression tests 4946311 check this more precise instruction.

Together the two controllers used 104 Kimi jobs for 145 requests.
Export 4946191 covers all 260 verified modules and separates the
80 new modules from the 180 older ones. The K872 attribution record
covers 90 proof deliveries and 47 ordinary statements. The other eight
deliveries belong to the two exhausted goals above.

## Two Verma actions and the real upper chart

Plan 4946230 led to controller 4946250 with 35 checked parents from
the preceding library. Its 55 verified modules survived review.
Job 4946281 checked four independent Counting probes after a missing
import of `CombUnipotent.Annihilator.Powers` left the open namespace
unresolved. Three ordinary statement receipts from 4946256 and their
original goal descriptions were retained. The fourth was a key
statement. No proof had been delivered on those four probes.

In the compact image calculation `UFCommonScalar` used
`compactTestNorm_smul` without its completeness instance. Review
of the statement, the [argument](../lean/blueprint/papers/lifts/common-column-image.md)
and deliveries 4946270, 4946279, 4946291 and 4946302 confirmed the
missing instance. The elementary scaling law itself follows from the
supremum formula. No supported environment recheck supplied the
missing assumption. The helper was retired with its original statement
and four failed proofs on file. The previously unattempted
`UFCommonApprox` already had the complete space required for the
unitary application. It passed in 4946371 without using the helper.

Job 4946343 checked the original ledger before plan 4946345 and
controller 4946347. The [incomplete row calculation](../lean/blueprint/papers/joseph/incomplete-rows.md)
uses typed quantifiers and evaluates the quotient map on a difference.
`JFibreRemainder` passed on its fourth proof in 4946381. Job 4946411
tested the resulting request guidance, including the compact scalar
hypothesis and definitional equality of the fixed column action.

Export 4946395 checked the 70 modules. Root build 4946396 found
two declarations called `radical_chart_transport`. The general
transport lemma keeps its public name. The new matrix version is
`BMSZ.Theory.LeviExtension.MatrixImage.radical_chart_transport`.
The two new callers open `MatrixImage`. The integrated revision
preserves the text of the three declarations and proofs. Job 4946401
built the root and checked the complete Reader and declaration
inventory. K873A through K873E replay the integrated declarations,
including the qualified name, with the original role counts.

## A single column and the first symmetric step

Plan 4946419 started controller 4946422 with the 70 previously checked
modules. At the next review 148 modules had passed. For the redundant
helper `JRankMap`, the ordinary statement in 4946515 and all four
proof deliveries in 4946516, 4946519, 4946525 and 4946527 were
compared with the [written argument](../lean/blueprint/papers/joseph/rank-column.md).
Each used `Representation.IntertwiningMap.ext` and tried to introduce
a vector while the target was still an equality of linear maps.
The proof would require another extensionality step. None of the
supported declaration environment changes applies. The statement
receipt, all four deliveries and the review hashes were retained.
The helper was retired without another request.

The existing pointwise scalar calculation suffices for the actual
dimension question. The prior goal `JRankOnce` had no proof request.
Its proof uses evaluation at a normalized vector to give a linear
bijection to the scalars. Job 4946534 checked the earlier receipts
and 148 verified parents before plan 4946537. Controller 4946539
issued just two requests. Both `JRankOnce` in 4946546 and
`JRankSimpleOnce` in 4946550 passed on the first proof.

The [Rayleigh comparison](../lean/blueprint/papers/lifts/rayleigh-step.md)
also exposed repeated use of the wrong summand in inequalities and
an incorrect cancellation inside a norm. The guidance now identifies
the summand when applying `add_le_add`, separates the vector equality
from the norm inequality and distinguishes the two extensionality
steps. Jobs 4946506 and 4946558 checked the rules. Export 4946552
checked the parents before selecting the 80 new modules. The final
library uses the qualified matrix transport name recorded for K873.

## The column paths and the continuous radical product

Job 4946578 checked the 150 earlier modules and the new declarations.
Plan 4946581 led to controller 4946584. All 18 column path modules
and 17 threshold modules passed. On the real radical 21 of 23
modules passed. The remaining proof of `InducedCoverLaw` was still
active after reaching the default 200000 heartbeats. Its only
dependent was `InducedCoverMatrixProduct`.

The original statement came from 4946635 and the proof from 4946646
with request `b008e4cbbbffbd8e551669e5`. In the [coordinate law](../lean/blueprint/papers/parabolic/radical-power.md)
the existing continuity theorem for the half commutator composes
with a pair of projections. In probe 4946680, even an isolated
increase to 800000 heartbeats failed. In 4946686 a local
`irreducible` attribute on
`BMSZ.Theory.LeviExtension.radicalCorrection` let the composite
elaborate at the original limit. The declaration and proof are
unchanged. The original file hash is
`3a2945171b461f6d0dcbed1322ad9b6e943ddf101bd2486a2a39c37ce4b18192`.
The file with the local attribute has hash
`f5c2e29874c0d4873e25979460fd7f7512e3781d20f6e682fd9cac5712e1fc76`.

[SHEAF db34a125e](https://github.com/jiajunma/SHEAF/commit/db34a125e63c28199df03ac160a779c1d6165631)
validates a single qualified name for this proof review and rejects
mixed hints. The [runtime pin](https://github.com/jiajunma/unipotentrepn/commit/94aa021e8be5025045881348ed8da20be1022545)
passed 4946705 after 42 template tests in 4946696. Jobs 4946698
and 4946700 prepared a plan differing only at this review.
Read-only check 4946703 verified 207 modules with zero requests and
no change to the ledger. Live controller 4946714 accepted the active
delivery and requested just the successor. Job 4946725 passed on the
first proof. Export 4946727 checked the parent sources, original
receipts and hashes before selecting 58 modules.

The guidance tested in 4946740 explains the composed continuity
argument and the definitional membership comparison from
`JPathKill`. The latter passed on its second proof.

## The first block, the diagonal and finite selection

During planning for [#880](https://github.com/jiajunma/unipotentrepn/issues/880)
the proposed `JDoubleMaps` gave the same intertwiner equality
as the exhausted `JRankMap`, with one binder moved. It was removed
before any request. Job 4946747 checked the unchanged signatures of
the other 20 Counting modules. Their proof uses the existing
`matrix_lift_multiplicity_one`, `rank_column_simple_once` and
`rank_column_include_ne`. All four earlier attempts remain recorded.

Plan 4946748 kept 208 modules and added 20 Counting, 25 induction
and 21 selection modules. Controller 4946757 finished the 274 modules
in 67 new Kimi jobs with 103 calls. The new proof of `JDoubleSpan`
passed on its third delivery. The first used a named argument absent
from the span induction rule. The second left distinct membership
predicates after simplification. The third used the induction cases
and changed membership to the underlying submodule explicitly.
The two diagonal retries corrected a rewrite and a slice membership
conversion. The [guidance](../tools/sheaf/kimi_guidance.py) now
covers span induction in a subrepresentation and the ambient space
in the actual coherent basis. Job 4946894 passed 43 guidance tests.

The inherited `InducedCoverLaw` proof had a second fresh compilation
in 4946757. The first private export expected only the 4946714
compilation. Job 4946847 verified both fresh results, matching each
against the recorded source, request, delivery and the corresponding
controller job. There was one statement delivery and one proof
delivery. This check changed no receipt or retry count.

## Basal stability and the lifted chart

For [#881](https://github.com/jiajunma/unipotentrepn/issues/881),
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[#809](https://github.com/jiajunma/unipotentrepn/issues/809), plan
4946904 kept the preceding 274 modules. Controller 4946909 checked
335 of 340 before draining. Its 82 child jobs finished normally.
Audit 4947039 checked the receipts and unmodified task history.

All four proofs of each of the two product statements failed on
the same two calls. The section in
[Detection](../lean/CombUnipotent/Annihilator/Detection.lean)
gave both stability projections an unused Verma multiplicity
hypothesis. The projections use only the basis and actions in
[B4](../lean/blueprint/papers/joseph/basal-split.md).
Two local `omit N in` commands remove precisely this parameter.
The proof terms and both applications remain unchanged.
Private base build 4947028 passed the library and reader checks.
Audit 4947047 found 37 declarations in seven affected owners.
K877D repeats those declarations under their original authorship.

The auxiliary disjointness proof from 4946951 exhausted the default
heartbeat limit. Diagnostic job 4946990 and isolated check 4947037
both exited unsuccessfully. The latter built the two stability
applications unchanged before the unsuccessful transparency probes.
No probe supplied accepted evidence. The unused auxiliary is archived.
The previously untouched map application uses Mathlib's
`LinearIndependent.disjoint_span_image` on the two disjoint label sets.
Its first two proofs tried to rewrite by a one-way implication.
The third delivery 4947082 passed, followed by 4947085 for the
direct sum. Job 4947059 ran 44 hint tests including implicit basis
arguments, unused stability parameters and disjoint spans.

Plan 4947057 kept the same ledger. Read-only check 4947058 verified
337 modules without a request. Controller 4947066 accepted the
original first proofs from 4946998 and 4947013 byte for byte with
all eight earlier failures preserved. Only the map application and
the final split needed new requests. The controller finished all
339 retained modules. Export 4947087 checked sources, jobs and
attribution, including the original attempts and the base change.
K877A through K877C cover 63 Kimi proofs from 74 deliveries, 42
ordinary Kimi statements from 43 deliveries, 21 selected statements
and three definitions. The archived auxiliary is outside those totals.

## The first block and two translations

For [#882](https://github.com/jiajunma/unipotentrepn/issues/882),
[#689](https://github.com/jiajunma/unipotentrepn/issues/689)
and [#809](https://github.com/jiajunma/unipotentrepn/issues/809),
the signature checks ran in 4947056, 4947063 and 4947076.
Before dispatch 4947092 caught a collision with an earlier algebra
action name. The two specializations to the principal span received
distinct names. The types agreed with the checked inputs.
Preparation 4947093 and plan 4947094 kept all 339 previous modules
and the existing attribution ledger.

Controller 4947095 verified 387 modules. Export 4947189 checked the
retained proofs and the 45 child jobs of the new scope. The 48 added
modules have 47 Kimi proofs from 51 deliveries, 28 ordinary Kimi
statements from 29 deliveries, 19 selected statements and two
definitions. No role exhausted its allowance. In particular the
principal block, the two translation laws on one chart and the
symbol of a scalar relation passed in this controller.

Two attempts at the inner product estimate failed on the parameter
of `squeeze_zero_norm`. Supplying the typed real limit fixed the
bound. In the power limit the successful proof keeps the composition
with the real embedding through the power step. Job 4947240 checked
45 hint tests with both cases restricted to the corresponding unitary
proof prompts. The translation proof gives the multiplication law
explicitly before the proof of compatibility.

## Column types and normalized sections

For [#883](https://github.com/jiajunma/unipotentrepn/issues/883),
[#884](https://github.com/jiajunma/unipotentrepn/issues/884),
[#689](https://github.com/jiajunma/unipotentrepn/issues/689) and
[#809](https://github.com/jiajunma/unipotentrepn/issues/809),
SHEAF verified 62 new theorems in the scopes run by 4947257,
4947664, 4948653, 4948899 and 4949029. The 62 selected proofs
account for 82 Kimi deliveries. The 38 ordinary statements account
for 39 Kimi deliveries. Codex supplied 24 selected statements.
Preview 4949073 and final export 4949096 agree on all 62 records.
The export excludes the additional right dual and contraction
work in the last scope.

### Preserving the original proofs

The four attempts at the continuous shift stopped on the product
Borel instance. The first already used the two second countability
lemmas. Job 4947324 confirmed the missing import and 4947496 checked
the proof with that import. Job 4948814 confirmed the first proofs
of chart measure, column membership, determinant and square root.
The local elaboration hints addressed the topology projections,
membership of the actual column and the Borel instance for the
matrix space. Check 4948842 replayed all four without dispatch.
Each recovery kept the original theorem, proof bytes and four
attempts. Jobs 4947384 and 4948832 checked the original receipts.
The first proof of the column identification had a misplaced
argument. Check 4948828 isolated it and the second proof passed.

### Direct applications

Four failed attempts at vanishing used a dimension test without
its finite dimensionality hypothesis. The proof at lower degrees
uses the subsingleton intertwiner space directly. In the conjugation
estimate the pointwise isometry comparison of 4948824 supplies
the bound before passing to a limit. The remaining failed auxiliaries
concerned the carrier of the first column and rewriting inside the
integral. Job 4948959 tested the column proofs, 4948967 checked the
eight deliveries and 4948986 checked the explicit column type.
The previously unattempted applications now invoke the support
theorem with that carrier and the pointwise Jacobian inside the
Haar formula. The stopped roles kept their four deliveries each.

Job 4949083 passed 51 tests of the prompt rules. They cover the
product topology, the zero intertwiner space, the column carrier
and reduction of integral expressions. The same tests cover explicit
subgroup elements, the algebra basis in an induction and the
orientation of the matrix power formula observed in the next scope.

## Right duals and real contraction

For [#885](https://github.com/jiajunma/unipotentrepn/issues/885)
and [#809](https://github.com/jiajunma/unipotentrepn/issues/809),
K880A and K880B cover 14 results on the right action and 10 on
contraction. The 24 Kimi proofs took 32 deliveries. Kimi supplied
all 14 ordinary statements on their first delivery. Codex supplied
10 selected statements. The preview in 4949339 and export in
4949491 agree byte for byte. The role audit ran in 4949500.
The export from 4949269 covers only this selection.

The original attempt to derive injectivity omitted a hypothesis at
a call to a splitting lemma. Job 4949220 isolated the missing
argument. The proof of support now uses simplicity on the full
group to deduce injectivity from a nonzero map, then takes one
retraction detecting every nonzero vector. The four attempts at
the previous auxiliary remain charged. Neither the passage from
the quotient nor the first degree of the original type follows
from that retraction alone.

The conjugation argument uses the same matrix coefficients in the
test and in the contracting element. The trace identities are needed
only up to the matrix size. The exclusion result keeps the hypotheses
on the words, vectors and transport. Job 4949228 passed 52 prompt
tests including explicit coherent carriers, real frame coordinates
and scalar rewrites in the unitary translate.

## The radical determinant and the common domain

K881A for [#689](https://github.com/jiajunma/unipotentrepn/issues/689)
and K881B for [#809](https://github.com/jiajunma/unipotentrepn/issues/809)
contain 24 proofs and five definitions. Kimi supplied the 24 proofs
in 29 deliveries and the 12 ordinary statements in 12 deliveries.
Codex supplied the definitions and 12 selected statements. Exports
4949808 and 4949857 from 4949269 agree byte for byte. Job 4950013
checked the roles and deliveries.

All four attempts at the earlier frame entry auxiliary remain on
record. The isolated checks in 4949187 and the review in 4949225
preceded the direct determinant argument. It uses the coordinate
identity on each basis element in the absolute determinant formula.
The resulting section derivative still requires the prescribed
real frame, chart, factorization, jets and continuity.

The unitary argument keeps the invariant domain separate from
the ambient Hilbert space. The isometry relates the two norms and
the action on each translate. The scalar identities are used on
the domain. The test and the final contraction are in the Hilbert
space. Job 4949744 passed 53 guidance tests including quotient
parameters, real scalars and explicit domain arguments.

## The right quotient and the first output

K882A for [#886](https://github.com/jiajunma/unipotentrepn/issues/886)
and K882B for [#809](https://github.com/jiajunma/unipotentrepn/issues/809)
bring four definitions and 19 proofs into the library. Exports
4950022 and 4950093 agree byte for byte. Job 4950223 checked 23
proof deliveries, 13 statement deliveries for 12 ordinary statements
and seven selected statements by Codex.

The first lift into the actual coherent span exhausted the default
heartbeat limit. Checks at 800,000 and 1,000,000 heartbeats in
4949597 exposed the same application mismatch at the same argument.
The controller confirmed that diagnosis in 4949885. Kimi supplied
a second proof with the source, ambient space and quotient data
fixed at the application. The support and exclusion theorems used
this lift. The full integral subgroup condition enters at support.

The proof of `UFOutputExclude` used the homogeneity result from
`UFOutputTest` without importing its module. The original receipt
from 4949369 passed with that single import in 4949471. The service
interruption in 4949391 returned no proof. The reviewed dependency
in 4949885 kept the original statement and proof byte for byte.
The role record counts one delivery and one service failure. The
test still needs the specified action, domain and output estimates.

Job 4950162 passed 54 guidance tests. Two mapped basis vectors at
different indices require both images to be exposed. Rewriting the
first image alone left the second unchanged in two attempts. The
updated guidance also covers the order of composed injections and
explicit arguments for Cartan and dual maps.

## Dual multiplicities, the radical basis and common selection

K883A for [#887](https://github.com/jiajunma/unipotentrepn/issues/887),
K883B for [#689](https://github.com/jiajunma/unipotentrepn/issues/689)
and K883C for [#809](https://github.com/jiajunma/unipotentrepn/issues/809)
add five definitions and 30 Kimi proofs. The reviewed export 4950336
matches preview 4950309. Job 4950562 checked the original bodies,
35 proof deliveries, 19 statement deliveries for 18 ordinary
statements and 12 selected statements.

The first equivalence candidate `JPowerDualIso` did not finish
elaborating. Enlarged diagnostic limits and four local settings
in 4950097 did not resolve the timeout. The single request remains
parked. It has no accepted proof or recorded success. The argument
now proves that any surjective equivariant linear map from the dual
in finite dimension is an equivalence with its given values. In the
polynomial application each invariant form gives such a realization
with the pure power evaluation identity. The trace and multiplicity
arguments use this explicit realization. The original trace statement
had no earlier delivery.

The two grades yield the real orthonormal frame used for every
factored section. The sampling theorem selects one tail in the
common invariant domain for the whole family, under the stated
operator hypotheses. Neither result discharges the remaining
geometric or analytic inputs of its application.

Job 4950348 passed 55 guidance tests. The reviewed hints distinguish
the carrier of two coherent bases, a restriction viewed as a
representation, the real and complex dyadic scalars and the binders
of the reindexed estimates. The carrier diagnostic alone does not
establish the outstanding coefficient lemma for #888.

## Forward derivatives and compact paths

K884A and K884B for [#689](https://github.com/jiajunma/unipotentrepn/issues/689)
and K884C and K884D for [#809](https://github.com/jiajunma/unipotentrepn/issues/809)
add 28 theorems. Export 4950691 matches preview 4950688. Job 4950721
checked all 28 original Kimi proof bodies from 32 deliveries, 20
statement deliveries for 19 ordinary statements and nine selected
statements.

The first two forward statements in 4950233 used a common prefix
opening a namespace absent from their imports. Their submitted
signatures already agreed with the specifications. Job 4950303
compiled the same statements with only the unused opening removed.
The reviewed controller 4950537 reused both signatures from 4950247,
then obtained one proof each in 4950571 and 4950572. No second statement
was requested. The scalar kernel calculation preserves the full action
on the section. Concrete section jets and the cycle comparison remain open.

The compact paths bound the displacement on a common neighbourhood.
The fixed radius approximation and the dyadic exclusion now give one
conditional bound for all radii. Neither the projection nor the
integrated positive pair has been constructed by these steps.

After review, 4950698 passed 56 guidance tests. The new instructions
distinguish the ambient space from a nested submodule, a nonzero
intertwiner from surjectivity, a group identity from its matrix entries
and two different derivative hypotheses in the path argument.

## Real coefficients and detected summands

K885A and K885B for [#888](https://github.com/jiajunma/unipotentrepn/issues/888)
and [#889](https://github.com/jiajunma/unipotentrepn/issues/889),
K885C for [#689](https://github.com/jiajunma/unipotentrepn/issues/689)
and K885D for [#809](https://github.com/jiajunma/unipotentrepn/issues/809)
add 40 theorems. Preview 4950794 and export 4950798 agree. The earlier
authorship check 4951073 only recognized a previous spelling correction.
Job 4951076 checked the submodule projection against the archived
candidate, compiled source and probe. It matched 40 original Kimi
proof bodies from 48 deliveries and 29 ordinary statements from 29
deliveries. Eleven selected statements came from Codex.

The four deliveries for `JColumnVerma` all concerned the same goal.
The first and third required Lean to see the additive group on the
submodule underlying both bases. The remaining two did not determine
the carrier or module structure. The first proof used the real
multiplicity hypothesis on the same coherent family space. Probe
4950587 verified this proof after locally specifying the submodule
group for the original coefficient lemma. Controller 4950719 used
the original first delivery from 4950308, checked the original
statement separately and retained all four attempts. No fifth proof
was requested. The final ledger counts the first delivery as accepted.

The general embedding criterion uses the ambient operator restricted
to the principal span. It proves an embedding for a detected self-dual
simple type. It does not require the unresolved standalone quotient
candidate. The compact test estimate still requires actual averages.
After the review, 4951006 passed 57 guidance tests, including selection
of the carrier for dual actions and the inner map in continuity at zero.

## Integral columns and the defining height

K886A, K886C, K886F and K886G cover 37 theorems for
[#888](https://github.com/jiajunma/unipotentrepn/issues/888),
[#890](https://github.com/jiajunma/unipotentrepn/issues/890)
and [#891](https://github.com/jiajunma/unipotentrepn/issues/891).
K886B and K886D cover 10 theorems for
[#689](https://github.com/jiajunma/unipotentrepn/issues/689).
K886E and K886H cover 19 for
[#809](https://github.com/jiajunma/unipotentrepn/issues/809).
Export 4951813 checked 684 modules and selected 66 theorems from
controller 4951656. The earlier preview 4951798 used an old diagnostics
directory for the source lookup. The final check separated these paths
and checked the original files. It matched 66 Kimi proof bodies from
85 deliveries and 39 ordinary statements from 41 deliveries. Codex
supplied 27 selected statements.

After resource stops, 4950771 and 4950783 checked the original active
deliveries for dual support and quotient evaluation. The first used
the submodule additive group. The second kept the normalized operator
opaque within that file. After four failures each, 4951406 and 4951449
checked three more original proofs. The subrepresentation action uses
membership of its submodule. The function composition equation uses
the full function. The duality lemmas use the additive group of the
column in both occurrences. Controller 4951656 accepted the second
`JIntegralGenerated`, third `InducedVelocityJoint` and first
`JColumnSelf` deliveries. Each retains all four attempts.

The four failed proofs of `JIntegralCoset` remain parked. The general
range criterion and uniqueness of the preimage apply to the actual
translated coefficients. Only the undispatched application changed
dependencies. The simple restricted column and its ambient generation
are separate conclusions. The right quotient application still awaits
the bidual and embedding checks. The weak cycle and integrated
positivity are separate applications. Job 4951534 passed 58 tests of
the updated guidance on sum binders, invariant submodules and limits.

## K841A through K841D

[Proof batch #841](https://github.com/jiajunma/unipotentrepn/issues/841)
landed in `55ccd27695bda5ad1decf0670e69bfb0297b5d19`. It preserves the
24 previously checked lattice modules. The four batches cover 364
theorems in 375 owner modules. Codex supplied the definitions and 70
key interfaces. Kimi supplied 294 ordinary statements and all 364 proofs.

| Role | First attempt | Second attempt | Third attempt | Fourth attempt | Counted translations |
|---|---:|---:|---:|---:|---:|
| Statement | 285 | 9 | 0 | 0 | 303 |
| Proof | 302 | 52 | 8 | 2 | 438 |

The attempt columns count accepted translations by their position.
The nine statement service failures are excluded from the totals.
Integration made the ambient spaces explicit and used the named restriction
map in five wall calculations. Their modules are `WallByCells`,
`WallCutCriterion`, `WallExact`, `WallUpper` and `WallWeighted`. The
recorded hashes cover the published proofs, including these elaboration
adjustments. The proof bodies contain 3,165 counted lines under the
[project counting rule](../tools/formal_geyser/authors.py).

The [packet bound](../lean/blueprint/src/chapters/packet_descent_bound.tex)
requires the construction and descent data.
The [wall calculation](../lean/blueprint/src/chapters/wall_cutoff.tex)
requires the application to the continuation system.
The [signed lattice](../lean/blueprint/src/chapters/signed_lattice.tex)
and [central summands](../lean/blueprint/src/chapters/central_rank_parts.tex)
retain the geometric rank comparisons.
The [detection](../lean/blueprint/src/chapters/symbol_detection.tex) and
[radical quotient](../lean/blueprint/src/chapters/positive_howe_quotient.tex)
arguments give the conditional simplicity and positivity deduction.
Occurrence, rank equality, the invariant pairing and integration to a
unitary representation must be checked for the specified group.
