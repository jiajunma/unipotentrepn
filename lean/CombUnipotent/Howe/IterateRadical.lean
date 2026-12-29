import CombUnipotent.Howe.IterateMatrix

/-!
# The integral radical under a tensor equivalence

Approximation on the right by compact finite functionals gives the
comparison for arbitrary completed tensors on the left.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

open MeasureTheory.Measure
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace IntegralModel
variable {S A : ClassicalGroup} {Q R : SchrödingerPair S A}
  {X Z : Action A.G} {m n : Measure A.G} [m.IsHaarMeasure] [n.IsHaarMeasure]
  (D : IntegralModel Q X m) (F : IntegralModel R Z n)
  (T : OscillatorMatch Q R) (e : X.V ≃L[ℂ] Z.V)
  (he : ∀ g x, e (X.act g x) = Z.act g (e x))

include he

theorem transport_radical (z : CompletedTensor X.V (Model Q.dim)) (hz : z ∈ D.matrix.form.ker) :
    CompletedTensor.congr e T.e z ∈ F.matrix.form.ker := by
  rw [F.radical_iff]
  intro w f
  let L : CompletedTensor F.Y.V (Model R.dim) →L[ℂ] ℂ :=
    ⟨F.matrix.form (CompletedTensor.congr e T.e z),
      F.matrix.continuous_form.comp (continuous_const.prodMk continuous_id)⟩
  have hc : IsClosed {v : F.Y.V | L (pureTensor v f) = 0} :=
    isClosed_eq (L.continuous.comp (continuous_pureTensor.comp
      (continuous_id.prodMk continuous_const))) continuous_const
  refine closure_minimal ?_ hc (F.paired.right.toSmoothModerate.compact_dense w)
  intro u hu
  obtain ⟨v,hv⟩ := D.match_dual F e he hu
  change F.matrix.form (CompletedTensor.congr e T.e z) (pureTensor u f) = 0
  rw [D.match_integral F T e he hv,(D.radical_iff z).mp hz,smul_zero]

theorem transport_radical_iff (z : CompletedTensor X.V (Model Q.dim)) :
    z ∈ D.matrix.form.ker ↔ CompletedTensor.congr e T.e z ∈ F.matrix.form.ker := by
  refine ⟨D.transport_radical F T e he z,fun h ↦ ?_⟩
  have hi (g) (x) : e.symm (Z.act g x) = X.act g (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  have hu := F.transport_radical D T.symm e.symm hi _ h
  change (CompletedTensor.congr e T.e).symm (CompletedTensor.congr e T.e z) ∈
    D.matrix.form.ker at hu
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hu

theorem quotient_transport :
    ∃ i : D.left.V ≃L[ℂ] F.left.V, ∀ z,
      i (D.matrix.form.ker.mkQ z) = F.matrix.form.ker.mkQ (CompletedTensor.congr e T.e z) := by
  let a := CompletedTensor.congr e T.e
  let N := F.matrix.form.ker
  have h : D.matrix.form.ker = (N.mkQL.comp a.toContinuousLinearMap).toLinearMap.ker :=
    Submodule.ext fun z ↦ (D.transport_radical_iff F T e he z).trans
      (Submodule.Quotient.mk_eq_zero N).symm
  exact OpenCell.quotient_exact h (N.mkQ_surjective.comp a.surjective) (N.isOpenMap_mkQ.comp a.isOpenMap)

end IntegralModel

end BMSZ.Howe.SmoothTower
