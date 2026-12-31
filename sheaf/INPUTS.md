# Mathematical inputs after the migration

[Migration #830](https://github.com/jiajunma/unipotentrepn/issues/830) ·
[Field inventory](migration/inputs.tsv) · [Proof tasks](../lean/blueprint/papers/issues.md) ·
[Verification ledger](../lean/blueprint/papers/VERIFICATION.md)

## Reading a statement

[LocalData](../lean/CombUnipotent/LocalData.lean) selects objects for a
particular argument. A predicate such as `RegularCharactersOn D` requires a
proof of `P.RegularCharacters` for each selected packet `P`. An instance of
`Fact (LocalData.RegularCharactersOn D)` is a hypothesis. The term `h.out P hp`
applies that proof at `hp : P ∈ D.packets`. Inspect the origin of `h`, the
actual object and the set used by the application. An empty domain supplies no
result about a specified packet.

For a single packet, `Packet.count_eq` and `Packet.validated` take regular
characters, the family order and the geometric cutoff at that packet. At the
[good wall](../lean/CombUnipotent/Theory/GoodIntegralActualGoodList.lean),
`wall_iff` restricts to the given evaluation and precisely its index-two
restrictions. The connected case has no restriction. The disconnected case
uses the full compact action and the prescribed restriction theorem.
Stage and induced-section hypotheses at that wall still require proofs.

The [ten-row deduction](../lean/CombUnipotent/Theory/MainTheorem.lean)
has a separate statement specification. Inspect the row constructors as well
as the theorem arguments. In the other classical rows, for example, the
construction and packet inputs also use character action, primitive theory
and Clifford theory. The [action-level application](../lean/CombUnipotent/Theory/PaperTheorem.lean)
requires its row comparison. [The independent JAMS target](../lean/CombUnipotent/Theory/JAMSUnitarity.lean)
still requires the indicated constructions on the original groups. A kernel
check of one of these deductions preserves its hypotheses. For the paper
goals retain the full compact group on the pair, establish the positive form
and then obtain the unitary representation of the specified group.

## Accounting for the previous interface

The inventory has one row per former field. Each work code links through
the [work table](../lean/blueprint/papers/work.tsv) to the issue for the
actual mathematical application or the recorded specialization. Multiple
inputs can occur in the same proof task. A link does not assert the truth of
a general theorem on arbitrary models.

* **Two specializations.** The [matrix comparisons](../lean/CombUnipotent/Theory/StageMatrixIdeals.lean)
  use a presentation fixed independently of the character. Pull back the
  maximal ideal over the full center for each extension and intersect the two
  ideals for the invariant center. The singular case identifies the two
  extensions. The [abstract ring argument](../lean/CombUnipotent/Theory/CentralDuflo.lean)
  retains its explicit hypothesis. The [painted-row comparison](../lean/CombUnipotent/Theory/GoodSiegelChart.lean)
  applies the [native decomposition](../lean/CombUnipotent/Analysis/NativeRallisComplete.lean)
  to the very factors of the row program, with the strict lower sequence in
  the quaternionic case, including total size two. On the [chosen flags](../lean/CombUnipotent/Theory/GoodIntegralActualRegistry.lean)
  the character domain is the original catalog's. Only the
  [optional distribution proof](../lean/CombUnipotent/Theory/GoodIntegralActualCharacterInputs.lean)
  extends the tests to the actual doubled groups.
* **Three unused transfers.** The former real-group projections had no users
  beyond their forwarding lemmas. The underlying
  [mathematical predicates](../lean/CombUnipotent/Theory/RealGroup.lean) remain
  available. No new proof of those predicates is claimed.
* **Forty-four conditional inputs.** Each has a separate quantified predicate
  at its own domain. Some restrictions have direct proofs, such as the
  [small-stage orbit tests](../lean/CombUnipotent/Theory/GoodPrimitiveScope.lean).
  Follow the actual witnesses before marking a paper application complete.
  In particular, the cycle comparison at a chosen section and its top
  wavefront formula are independent of the support bound. The
  [Howe record](../lean/blueprint/papers/HOWE.md) distinguishes the
  correspondence from occurrence, nonvanishing, cycles and positivity.

The separately movable annihilator-variety results live under
`BMSZ.Counting.Continuation.AV`. The [density witness](../lean/CombUnipotent/AC/DenseWitness.lean)
is explicit on the corresponding AC route. Check the `PrimitiveOrbit`
premise when taking [the dimension argument](../lean/CombUnipotent/AC/WitnessDimension.lean).

## Proof tasks for the selected objects

The following tasks concern actual applications. None is a prerequisite
for the migration. The [work table](../lean/blueprint/papers/work.tsv)
records the prerequisites of each task. A paper can have other routes.

| Input | Proof task |
|---|---|
| `SmoothVectorsOn` | [#831](https://github.com/jiajunma/unipotentrepn/issues/831) · Identify compact smooth vectors in each Hilbert model used on the painted rows |
| `CharacterAdditiveOn` | [#832](https://github.com/jiajunma/unipotentrepn/issues/832) · Prove character additivity on the exact sequences used in the filtered comparison |
| `NormalizedTraceOn` | [#833](https://github.com/jiajunma/unipotentrepn/issues/833) · Realize the normalized constant term on the outer induction charts |
| `UnitaryTensorsOn`, `UnitaryDualsOn` | [#834](https://github.com/jiajunma/unipotentrepn/issues/834) · Construct the adjacent completed quotients and separating duals in the unitary tower |
| `UnitaryJacobiOn`, `UnitarySumOn` | [#835](https://github.com/jiajunma/unipotentrepn/issues/835) · Identify the Jacobi and orthogonal sum models in the two unitary tests |
| `UnitaryOriginOn`, `UnitaryDualityOn` | [#836](https://github.com/jiajunma/unipotentrepn/issues/836) · Construct the two unitary seeds and verify contragredient transport |
| `UnitaryFairOn`, `WeaklyFairOn` | [#837](https://github.com/jiajunma/unipotentrepn/issues/837) · Realize the weakly fair unitary modules and identify the packet members |
| `UnitaryThetaOn`, `UnitaryPrimitiveOn` | [#838](https://github.com/jiajunma/unipotentrepn/issues/838) · Verify the one-step unitary theta comparisons used by the corrected recursion |

The [compact jet theorem](../lean/CombUnipotent/Howe/CompactJetStage.lean)
gives strong derivative recovery under its stated action hypothesis.
The [older stage predicate](../lean/CombUnipotent/Theory/SmoothGlobalization.lean)
ranges over every regular source at a selected stage. For the integral
application isolate the predecessor, action, unitary form and embedding.
Check the required comparison in that model. The independent
[character argument](../lean/CombUnipotent/Theory/DistributionFiltered.lean)
requires additivity on the actual exact sequences, in addition to any
independence assertion. The normalized induction formula has its own
[realization](../lean/CombUnipotent/Theory/ParabolicTraceFactored.lean).

## Provenance and checks

The frozen public [pre-removal revision](https://github.com/jiajunma/unipotentrepn/tree/ef755949c)
has 3,584 project constants in 577 modules in the reverse reference closure
of the former class. This count includes the class itself and generated
constants. It follows types and bodies in the defining module, with 3,568
direct users and 3,528 direct type users. The namespace also contained
independent definitions and proofs. Historical replay rows keep their
original names, modules, statement checks and digests.

The integration uses the existing #574 matrix proofs through `8a2ab51c4`
(including Kimi's `7cc89e34a`) and the #513 native proof in `f90911c78`
(including Kimi's `c37839420`). The direct and strict projections and
the optional-domain comparison also use the reviewed #513 and #547 work in
`8f829377a` and `814f28c86` and the preserved working drafts. The [JAMS proof ledger](../lean/blueprint/papers/jams_authors.tsv)
records the five Kimi proof bodies at their original revisions. Their
hashes still match the integrated bodies after adapting the surrounding
binders. The integrated proofs specialize arguments and remove the old
adapters. They do not inherit verification from those checkouts.

Run `python3 tools/sheaf/inputs.py` to check the map and the referenced
work items. Pass `--inventory FILE` on a private, fresh export from the
complete Lean root to check declaration kinds and the absence of any former
class, projection or use in types or values. This syntactic check complements
the inspection of actual parameters, model fields and kernel replay.
