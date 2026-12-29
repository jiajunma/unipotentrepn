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

theorem difference_inequality {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hp : ∀ v, 0 ≤ (B v v).re) (v w : V) :
    (B v w).re + (B w v).re ≤ (B v v).re + (B w w).re := by
  have h := hp (v - w)
  simp only [map_sub, LinearMap.sub_apply, Complex.sub_re] at h
  linarith

theorem adjoint_square_sum {ι : Type} [Fintype ι] {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (A : ι → ι → Module.End ℂ V)
    (ha : ∀ i j v w, B (A i j v) w = B v (A j i w)) (x : V) :
    (∑ i, ∑ j, (B (A j i x) (A j i x)).re) =
      (B x ((∑ i, ∑ j, A i j * A j i) x)).re := by
  simp only [ha, LinearMap.sum_apply, Module.End.mul_apply, map_sum, Complex.re_sum]

theorem casimir_interval (m r y : ℝ) (hm : 1 < m) (hy : 0 < y)
    (h : r ^ 2 * y ≤ m * ((r ^ 2 - m * (m - 1) / 4) * y)) :
    m / 2 ≤ |r| := by
  have hprod : 0 ≤ ((r ^ 2 - (m / 2) ^ 2) * (m - 1)) * y := by
    linarith only [h]
  have hm1 : 0 < m - 1 := by
    linarith
  have h0 : 0 ≤ r ^ 2 - (m / 2) ^ 2 := by
    by_contra hn
    have hneg : r ^ 2 - (m / 2) ^ 2 < 0 := not_le.mp hn
    have hinner : (r ^ 2 - (m / 2) ^ 2) * (m - 1) < 0 :=
      mul_neg_of_neg_of_pos hneg hm1
    have hmul : ((r ^ 2 - (m / 2) ^ 2) * (m - 1)) * y < 0 :=
      mul_neg_of_neg_of_pos hinner hy
    linarith
  apply (sq_le_sq₀ (by linarith : (0 : ℝ) ≤ m / 2) (abs_nonneg r)).mp
  rw [sq_abs]
  exact sub_nonneg.mp h0

end BMSZ.Theory.Paper.JAMS.Minimal
