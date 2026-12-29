import CombUnipotent.Howe.StepHead

/-!
# Integral tests on a prescribed smooth dual

Nonvanishing is tested by one ordinary matrix integral. The kernel
test must range over completed tensors on the left. It suffices to
use pure tensors on the right.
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

namespace IntegralModel
variable {S A : ClassicalGroup} {Q : SchrödingerPair S A} {X : Action A.G}
  {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)

theorem radical_iff (z : CompletedTensor X.V (Model Q.dim)) :
    z ∈ D.matrix.form.ker ↔ ∀ y v, D.matrix.form z (pureTensor y v) = 0 := by
  constructor
  · intro h y v
    rw [show D.matrix.form z = 0 from h,LinearMap.zero_apply]
  intro h
  let f : CompletedTensor D.Y.V (Model Q.dim) →L[ℂ] ℂ :=
    ⟨D.matrix.form z,D.matrix.continuous_form.comp (continuous_const.prodMk continuous_id)⟩
  have e : f = 0 := CompletedTensor.ext _ _ h
  exact congrArg ContinuousLinearMap.toLinearMap e

theorem detects_iff :
    Function.Injective D.projection ↔
      ∀ z ∉ differences Q.ω (operators X), ∃ y v, D.matrix.form z (pureTensor y v) ≠ 0 := by
  rw [D.injective_iff]
  constructor
  · intro e z hz
    by_contra! h
    exact hz (e ▸ (D.radical_iff z).mpr h)
  intro h
  refine le_antisymm ?_ D.difference_le
  intro z hz
  by_contra e
  obtain ⟨y,v,hv⟩ := h z e
  exact hv ((D.radical_iff z).mp hz y v)

theorem pure_iff :
    Nontrivial D.left.V ↔ ∃ x u, D.matrix.form.ker.mkQ (pureTensor x u) ≠ 0 := by
  refine ⟨fun hn ↦ ?_,fun ⟨x,u,h⟩ ↦ ⟨_,0,h⟩⟩
  by_contra! h
  have := D.dual.left.separated
  have he : D.matrix.form.ker.mkQL = 0 := CompletedTensor.ext _ _ h
  obtain ⟨y,hy⟩ := exists_ne (0 : D.left.V)
  obtain ⟨z,rfl⟩ := D.matrix.form.ker.mkQ_surjective y
  exact hy (DFunLike.congr_fun he z)

theorem nonzero_iff :
    Nontrivial D.left.V ↔ ∃ x u y v,
      (∫ k, D.J (X.act k x) y * Q.ω.coeff (1,k) u v ∂m) ≠ 0 := by
  rw [D.pure_iff]
  apply exists_congr
  intro x
  apply exists_congr
  intro u
  have h : D.matrix.form.ker.mkQ (pureTensor x u) = 0 ↔
      ∀ y v, (∫ k, D.J (X.act k x) y * Q.ω.coeff (1,k) u v ∂m) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).trans ((D.radical_iff _).trans ?_)
    simp only [D.matrix.formula]
    rfl
  simp only [Ne,h,not_forall]

end IntegralModel

end BMSZ.Howe.SmoothTower
