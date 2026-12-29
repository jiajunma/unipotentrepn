import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Symplectic generators and the signed square calculation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Finset

theorem paired_compact_product {A : Type} [Ring A] [Algebra ℂ A] (x y u v : A) (a : ℂ)
    (ha : a*a = 1) :
    (x - a • u) * (y - a • v) = (x*y - a • (x*v)) + (u*v - a • (u*y)) := by
  simp only [sub_mul, mul_sub]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ha, one_smul]
  abel

theorem positive_compact_scalar (n : ℕ) (c : ℂ) (hc : c.re < 0) :
    0 < (2 * (n : ℂ) - 8 * c).re := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  norm_num [Complex.sub_re, Complex.mul_re]
  linarith

theorem diagonal_sum_correction {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [Ring A]
    [Algebra ℂ A] (E F : ι → A) (h : ∑ i, E i = 0) (k : ∑ i, F i = 0) :
    (∑ i, ((1 / 2 : ℂ) • E i + (1 / 2 : ℂ) • F i - (1 / 4 : ℂ) • (1 : A))) = (-(Fintype.card ι : ℂ) / 4) • (1 : A) := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, ← Finset.smul_sum, h, k, smul_zero,
    add_zero, zero_sub, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← neg_smul]
  congr 1
  ring

end BMSZ.Theory.Paper.JAMS.Minimal
