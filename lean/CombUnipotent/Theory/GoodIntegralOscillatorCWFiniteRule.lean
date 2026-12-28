import CombUnipotent.Theory.GoodIntegralOscillatorCWBifinite
import CombUnipotent.Theory.WavefrontColumnModel

/-! # Restriction of the ordinary character to the common tests -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open WavefrontRow.Incidence.Germs.Column
variable {φ ψ : R.G → ℂ}

theorem Operator.trace_rule (T : Operator A φ) (a : Object R A)
    {J : CharacterSpace R.G} (hJ : FiniteRule R.dg J A) (hφ : φ ∈ J.test) :
    J.trace A ⟨φ,hφ⟩ = FiniteTrace.tr T.op.toLinearMap := by
  have := T.finite
  have := a.dual
  let M := T.op.range
  let b := Module.finBasis ℂ M
  let v (i) := (b i).val
  let d (i) := (LinearMap.toContinuousLinearMap (b.coord i)).comp T.op.rangeRestrict
  have h : ∀ x, ∀ L ∈ (Set.univ : Set (A.V →L[ℂ] ℂ)),
      (∫ g, φ g * L (A.act g x) ∂R.dg) = ∑ i, d i x * L (v i) := by
    intro x L _
    rw [← T.value]
    let u := L.comp M.subtypeL
    have h := congrArg u (b.sum_repr (T.op.rangeRestrict x))
    simp only [map_sum,map_smul,smul_eq_mul] at h
    exact h.symm
  have he : ∀ x, (∀ L ∈ (Set.univ : Set (A.V →L[ℂ] ℂ)), L x = 0) → x = 0 := by
    intro x hx
    by_contra hn
    obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hn
    exact hL (hx L (Set.mem_univ _))
  rw [hJ _ _ _ v d Set.univ he h,FiniteTrace.tr,LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]
  rfl

def restrict (R : ClassicalGroup) : tests R →ₗ[ℂ] testFunctions R.G :=
  Submodule.inclusion fun _ h ↦ h.1

theorem restriction (a : Object R A) {J : ClassicalTests R.G}
    (hJ : FiniteRule R.dg J.space A) :
    (characters R).trace A = (J.trace A).comp (restrict R) := by
  rw [trace_of a]
  exact LinearMap.ext fun φ ↦ ((evaluation a φ).trace_rule a hJ φ.prop.1).symm

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
