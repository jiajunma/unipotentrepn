import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Diagonal corrections and the two ordered block polynomials -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Finset

theorem diagonal_quarter {A : Type} [Ring A] [Algebra ℂ A] (x : A) :
    x * x = (x - (1 / 2 : ℂ) • (1 : A)) * (x - (1 / 2 : ℂ) • (1 : A)) +
      (x - (1 / 2 : ℂ) • (1 : A)) + (1 / 4 : ℂ) • (1 : A) := by
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    mul_one, one_mul, smul_smul]
  module

theorem rectangle_product {P : Type} [Fintype P] {Q : Type} [Fintype Q] {A : Type} [Ring A]
    [Algebra ℂ A] (x : P → A) (y : Q → A) :
    (∑ i, ∑ j, (x i * y j + x i)) =
      (∑ i, x i) * (∑ j, y j) + (Fintype.card Q : ℂ) • (∑ i, x i) := by
  rw [Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Nat.cast_smul_eq_nsmul]

theorem rectangle_diagonal {P : Type} [Fintype P] {Q : Type} [Fintype Q] {ι : Type}
    [DecidableEq ι] {A : Type} [Ring A] [Algebra ℂ A] (a : P → ι) (b : Q → ι)
    (h : ∀ i j, a i ≠ b j) :
    (∑ i, ∑ j, if a i = b j then (1 / 4 : ℂ) • (1 : A) else 0) = 0 := by
  simp [h]

end BMSZ.Theory.Paper.JAMS.Minimal
