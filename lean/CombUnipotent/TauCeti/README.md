# Tau Ceti's strong Bruhat order and longest element

We adapted the dependency closure of
[LongestElement](https://github.com/TauCetiProject/TauCeti/blob/b6c2850491d06e718c80425ab2e156d2f2f1d1d8/TauCeti/GroupTheory/Coxeter/LongestElement.lean)
by the Tau Ceti contributors at revision `b6c2850491d06e718c80425ab2e156d2f2f1d1d8`.
The copies retain the original copyright and
[Apache License 2.0](LICENSE). [UPSTREAM.tsv](UPSTREAM.tsv) gives the original
URLs, Git blobs and SHA-256 digests of both versions, including
[the license](https://github.com/TauCetiProject/TauCeti/blob/b6c2850491d06e718c80425ab2e156d2f2f1d1d8/LICENSE).

Both projects use Lean 4.38.0-rc2. The upstream Mathlib commit is
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. The local pin is
`b5d6a12f76ab981adb878bb0dd9067d254ee5ece`. All paths now resolve
under `CombUnipotent.TauCeti`. Simplification attributes are local.

* [ZPowers](Algebra/Group/Subgroup/ZPowers.lean) retains only
  `Subgroup.mem_zpowers_iff_of_sq_eq_one`.
* [Basic](GroupTheory/Coxeter/Basic.lean) adapts the subgroup range API.
  [Matrix](GroupTheory/Coxeter/Matrix.lean), [Length](GroupTheory/Coxeter/Length.lean)
  and [StrongExchange](GroupTheory/Coxeter/StrongExchange.lean) support
  the step and parabolic calculations.
* [Parabolic](GroupTheory/Coxeter/Parabolic/Basic.lean) and
  [Bruhat](GroupTheory/Coxeter/Bruhat/Basic.lean) treat minimal representatives
  and the strong order. The latter uses explicit minimality arguments.
* [LongestElement](GroupTheory/Coxeter/LongestElement.lean) supplies the
  existence criterion and order reversal used in
  [the comparison](../../blueprint/papers/joseph/coxeter.md).

The comparison in [#849](https://github.com/jiajunma/unipotentrepn/issues/849)
identifies both step predicates on the same Mathlib Coxeter system and
passes to the reflexive transitive closures. Reversal uses a longest element.
The [OpenAI port](../KazhdanLusztig/README.md) supplies the regular
Hecke operators. No second Hecke algebra or extra Lake dependency is required.
