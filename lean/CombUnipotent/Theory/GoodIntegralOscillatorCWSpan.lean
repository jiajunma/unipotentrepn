import CombUnipotent.Theory.GoodIntegralOscillatorCWDetect

/-! # Finite linear combinations of order-zero distributions -/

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

variable {G : Type} [TopologicalSpace G] {V : Submodule ℂ (G → ℂ)}
    {T : V →ₗ[ℂ] ℂ}

theorem zero_order : OrderZero (0 : V →ₗ[ℂ] ℂ) := by
  intro S _
  exact ⟨0,le_rfl,fun _ _ _ _ _ ↦ by simp⟩

theorem scale_order (a : ℂ) (hT : OrderZero T) : OrderZero (a • T) := by
  intro S hS
  obtain ⟨M,hM,h⟩ := hT S hS
  refine ⟨‖a‖ * M,mul_nonneg (norm_nonneg _) hM,fun f B hB hs hb ↦ ?_⟩
  rw [LinearMap.smul_apply,norm_smul,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (h f B hB hs hb) (norm_nonneg _)

theorem sum_order {I : Type} {p : I → V →ₗ[ℂ] ℂ} (s : Finset I) (hp : ∀ i, OrderZero (p i)) :
    OrderZero (∑ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_order
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← sub_neg_eq_add]
    exact (hp i).sub (by simpa only [zero_sub] using zero_order.sub ih)

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
