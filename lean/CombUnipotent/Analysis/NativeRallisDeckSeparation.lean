import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NormNum

/-! # Separation for a pair of adjoint projections and the positive complement -/

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open scoped Classical

theorem left_separation {E : Type} [AddCommGroup E] [Module ℂ E]
    {H : Type} [AddCommGroup H] [Module ℂ H]
    (B : E →ₗ[ℂ] H →ₗ[ℂ] ℂ)
    (P : E →ₗ[ℂ] E) (Q : H →ₗ[ℂ] H)
    (h : ∀ x y, B (P x) y = B x (Q y))
    (hb : ∀ x, (∀ y, B x y = 0) → x = 0)
    (x : E) (hx : P x = x)
    (ha : ∀ y, B x (Q y) = 0) :
    x = 0 := by
  refine hb x ?_
  intro y
  have hxy := h x y
  rw [hx] at hxy
  exact hxy.trans (ha y)

theorem right_separation {E : Type} [AddCommGroup E] [Module ℂ E]
    {H : Type} [AddCommGroup H] [Module ℂ H]
    (B : E →ₗ[ℂ] H →ₗ[ℂ] ℂ)
    (P : E →ₗ[ℂ] E) (Q : H →ₗ[ℂ] H)
    (h : ∀ x y, B (P x) y = B x (Q y))
    (hb : ∀ y, (∀ x, B x y = 0) → y = 0)
    (y : H) (hy : Q y = y)
    (ha : ∀ x, B (P x) y = 0) :
    y = 0 := by
  apply hb y
  intro x
  calc
    B x y = B x (Q y) := by rw [hy]
    _ = B (P x) y := (h x y).symm
    _ = 0 := ha x

theorem paired_corner {E : Type} [AddCommGroup E] [Module ℂ E]
    {H : Type} [AddCommGroup H] [Module ℂ H]
    (B : E →ₗ[ℂ] H →ₗ[ℂ] ℂ)
    (P : E →ₗ[ℂ] E) (Q : H →ₗ[ℂ] H)
    (h : ∀ x y, B (P x) y = B x (Q y))
    (hQ : ∀ y, Q (Q y) = Q y) (x : E) (y : H) :
    B (P x) (Q y) = B x (Q y) := by
  rw [h x (Q y), hQ y]

theorem paired_kernel {E : Type} [AddCommGroup E] [Module ℂ E]
    {H : Type} [AddCommGroup H] [Module ℂ H]
    (B : E →ₗ[ℂ] H →ₗ[ℂ] ℂ)
    (P : E →ₗ[ℂ] E) (Q : H →ₗ[ℂ] H)
    (h : ∀ x y, B (P x) y = B x (Q y))
    (x : E) (y : H) (hy : Q y = y) :
    B (x - P x) y = 0 := by
  rw [map_sub, LinearMap.sub_apply, h x y, hy, sub_self]

theorem negative_zero {E : Type} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ[ℂ] E) (x : E) :
    (2 : ℂ)⁻¹ • (x - T x) = 0 ↔ T x = x := by
  constructor
  · intro h
    have h' : x - T x = 0 := (smul_eq_zero.mp h).resolve_left (by norm_num)
    exact (sub_eq_zero.mp h').symm
  · intro h
    simp [h]

theorem positive_remainder {E : Type} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ[ℂ] E) (ht : ∀ x, T (T x) = x) (x : E) :
    T (x - (2 : ℂ)⁻¹ • (x - T x)) = x - (2 : ℂ)⁻¹ • (x - T x) := by
  rw [map_sub, map_smul, map_sub, ht]
  rw [sub_eq_sub_iff_sub_eq_sub]
  rw [← neg_sub (T x) x, smul_neg, sub_neg_eq_add, ← two_smul ℂ,
    smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
