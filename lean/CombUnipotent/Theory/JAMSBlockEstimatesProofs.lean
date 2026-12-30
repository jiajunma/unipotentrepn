import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # The compact trace estimate from nonnegative diagonal values -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Finset
open scoped ComplexConjugate

theorem sum_difference_inequality {ι : Type} [Fintype ι] (f : ι → ι → ℝ)
    (h : ∀ i j, f i j + f j i ≤ f i i + f j j) :
    (∑ i, ∑ j, f i j) ≤ Fintype.card ι * ∑ i, f i i := by
  have hdiag1 : (∑ i, ∑ _j : ι, f i i) =
      (Fintype.card ι : ℝ) * ∑ i, f i i := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have hdiag2 : (∑ _i : ι, ∑ j, f j j) =
      (Fintype.card ι : ℝ) * ∑ i, f i i := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hswap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := by
    rw [Finset.sum_comm]
  have hsum : (∑ i, ∑ j, (f i j + f j i)) ≤
      ∑ i, ∑ j, (f i i + f j j) := by
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => h i j
  simp only [Finset.sum_add_distrib] at hsum
  rw [hswap, hdiag1, hdiag2] at hsum
  linarith

theorem sum_form_expansion {ι : Type} [Fintype ι] {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v : ι → V) :
    (B (∑ i, v i) (∑ i, v i)).re = ∑ i, ∑ j, (B (v i) (v j)).re := by
  rw [map_sum B v Finset.univ, LinearMap.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_sum, Complex.re_sum]

theorem trace_weight_square {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (D : Module.End ℂ V) (r : ℝ) (hr : ∀ x y, B x (D y) = (r : ℂ) * B x y)
    (hh : ∀ v w, B (D v) w = B v (D w)) (x : V) :
    (B (D x) (D x)).re = r ^ 2 * (B x x).re := by
  rw [hh x (D x), hr x (D x), hr x x]
  simp [Complex.mul_re] <;> ring

theorem endpoint_gap {a : ℝ} (ha : 1 ≤ a) :
    |a - 1| < a := by
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  linarith

end BMSZ.Theory.Paper.JAMS.Minimal
