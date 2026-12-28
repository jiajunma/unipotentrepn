import CombUnipotent.Theory.MixedBoundProjectedSupport

/-! # Independent monomials at every finite cutoff -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) {r : ℕ} (a : Fin r → Coordinate B.V) (n : ℕ)


theorem monomials :
    LinearIndependent ℂ (fun v : Fin r → Fin (n+1) ↦ monomial (exponent n v) (1:ℂ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc v
  have he := congrArg (fun p : MvPolynomial (Fin r) ℂ ↦ p.coeff (exponent n v)) hc
  rw [coeff_sum,Finset.sum_eq_single_of_mem v (Finset.mem_univ _)] at he
  · simpa [← map_smul,coeff_monomial] using he
  intro w _ h
  have ht : exponent n v ≠ exponent n w := fun e ↦ h (exponent_injective n e).symm
  rw [← map_smul,coeff_monomial,ite_eq_right ht]

theorem projection_count (h : Dominant B I a) :
    (n+1)^r ≤ size I B.V (r*n) := by
  have hh := (monomials (r := r) n).map' (on_coordinates B I a)
    (LinearMap.ker_eq_bot.mpr (independent B I a h))
  let b : (Fin r → Fin (n+1)) → truncation B I (r*n+1) :=
    fun v ↦ ⟨observed B I (box B n a v),box_occurs B I n a v⟩
  have hb : LinearIndependent ℂ b := by
    apply LinearIndependent.of_comp (truncation B I (r*n+1)).subtype
    simpa only [on_coordinates,Function.comp_def,LinearMap.comp_apply,
      AlgHom.toLinearMap_apply,rename_monomial] using! hh
  have := truncated_finite B I (r*n+1)
  rw [← rank_truncation B I]
  simpa only [Fintype.card_fun,Fintype.card_fin] using hb.fintype_card_le_finrank

end BMSZ.Theory.MixedBound
