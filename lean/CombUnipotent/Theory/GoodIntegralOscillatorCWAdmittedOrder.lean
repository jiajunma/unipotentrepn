import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedJets

/-! # The local finite order bound for distributions -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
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
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

variable {T U : testFunctions R.G →ₗ[ℂ] ℂ}

/-- On each compact support only finitely many invariant derivatives
enter the continuity bound. The order may depend on the compact set. -/
def FiniteOrder (T : testFunctions R.G →ₗ[ℂ] ℂ) : Prop :=
  ∀ S : Set R.G, IsCompact S → ∃ I : Finset (Word R), ∃ M : ℝ, 0 ≤ M ∧
    ∀ (f : testFunctions R.G) (B : ℝ), 0 ≤ B → Function.support f.val ⊆ S →
      (∀ w ∈ I, ∀ x ∈ S, ‖readJet w f x‖ ≤ B) → ‖T f‖ ≤ B * M

theorem finiteOrder_of_zero (h : OrderZero T) : FiniteOrder (R := R) T := by
  intro S hS
  obtain ⟨M,hM,h⟩ := h S hS
  refine ⟨{[]},M,hM,fun f B hB hs hb ↦ h f B hB hs fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · exact hb [] (Finset.mem_singleton_self _) x hx
  have hz : f.val x = 0 := by by_contra hn; exact hx (hs hn)
  rwa [hz,norm_zero]

theorem FiniteOrder.add (hT : FiniteOrder T) (hU : FiniteOrder U) : FiniteOrder (T+U) := by
  intro S hS
  obtain ⟨I,M,hM,a⟩ := hT S hS
  obtain ⟨J,N,hN,b⟩ := hU S hS
  refine ⟨I ∪ J,M+N,add_nonneg hM hN,fun f B hB hs hb ↦ ?_⟩
  rw [mul_add]
  exact (norm_add_le _ _).trans <| add_le_add
    (a f B hB hs (fun w hw ↦ hb w (Finset.mem_union_left _ hw)))
    (b f B hB hs (fun w hw ↦ hb w (Finset.mem_union_right _ hw)))

theorem FiniteOrder.scale (hT : FiniteOrder T) (z : ℂ) : FiniteOrder (z • T) := by
  intro S hS
  obtain ⟨I,M,hM,h⟩ := hT S hS
  refine ⟨I,‖z‖ * M,mul_nonneg (norm_nonneg _) hM,fun f B hB hs hb ↦ ?_⟩
  rw [LinearMap.smul_apply,norm_smul,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (h f B hB hs hb) (norm_nonneg _)

theorem FiniteOrder.sum {I : Type} {p : I → testFunctions R.G →ₗ[ℂ] ℂ}
    (s : Finset I) (hp : ∀ i, FiniteOrder (p i)) :
    FiniteOrder (∑ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact finiteOrder_of_zero zero_order
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hp i).add ih

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
