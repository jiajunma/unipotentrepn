import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NormNum

/-! # The negative summand of a linear involution -/

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open scoped Classical

theorem filtered_sign {E : Type} [AddCommGroup E] [Module ℂ E]
    (F : ℕ → Submodule ℂ E) (h0 : F 0 = ⊥)
    (T : E →ₗ[ℂ] E) (ht : ∀ x, T (T x) = x)
    (h : ∀ n x, x ∈ F (n+1) → T x + x ∈ F n) :
    ∀ n x, x ∈ F n → T x = -x := by
  intro n
  induction n with
  | zero =>
      intro x hx
      rw [h0, Submodule.mem_bot] at hx
      subst x
      simp
  | succ n ih =>
      intro x hx
      have e := ih (T x + x) (h n x hx)
      rw [map_add, ht] at e
      have e' : T x + x = -(T x + x) := by
        calc
          T x + x = x + T x := add_comm _ _
          _ = -(T x + x) := e
      have htwo : (2 : ℂ) • (T x + x) = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr e'
      rcases smul_eq_zero.mp htwo with h2 | hu
      · norm_num at h2
      · exact add_eq_zero_iff_eq_neg.mp hu

theorem negative_range {E : Type} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ[ℂ] E) (ht : ∀ x, T (T x) = x) (x : E) :
    T ((2 : ℂ)⁻¹ • (x - T x)) = -((2 : ℂ)⁻¹ • (x - T x)) := by
  rw [map_smul, map_sub, ht, ← smul_neg, neg_sub]

theorem negative_fixes {E : Type} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ[ℂ] E) (x : E) (hx : T x = -x) :
    (2 : ℂ)⁻¹ • (x - T x) = x := by
  rw [hx, sub_neg_eq_add, ← two_smul ℂ x]
  exact inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0) x

theorem negative_natural {E : Type} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ[ℂ] E) (U : E →ₗ[ℂ] E)
    (h : ∀ x, T (U x) = U (T x)) (x : E) :
    (2 : ℂ)⁻¹ • (U x - T (U x)) = U ((2 : ℂ)⁻¹ • (x - T x)) := by
  rw [map_smul, map_sub, h x]

theorem negative_adjoint {E : Type} [AddCommGroup E] [Module ℂ E]
    {H : Type} [AddCommGroup H] [Module ℂ H]
    (B : E →ₗ[ℂ] H →ₗ[ℂ] ℂ)
    (T : E →ₗ[ℂ] E) (S : H →ₗ[ℂ] H)
    (h : ∀ x y, B (T x) y = B x (S y)) (x : E) (y : H) :
    B ((2 : ℂ)⁻¹ • (x - T x)) y = B x ((2 : ℂ)⁻¹ • (y - S y)) := by
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, h x y]

theorem negative_factor {E : Type} [AddCommGroup E] [Module ℂ E]
    {H : Type} [AddCommGroup H] [Module ℂ H]
    (T : E →ₗ[ℂ] E) (L : E →ₗ[ℂ] H)
    (h : ∀ x, L (T x) = -L x) (x : E) :
    L ((2 : ℂ)⁻¹ • (x - T x)) = L x := by
  rw [map_smul, map_sub, h x, sub_neg_eq_add, ← two_smul ℂ (L x)]
  apply inv_smul_smul₀
  norm_num

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
