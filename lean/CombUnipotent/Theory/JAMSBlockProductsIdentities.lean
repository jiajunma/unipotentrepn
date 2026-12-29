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

theorem remove_halves {P : Type} [Fintype P] {A : Type} [Ring A] [Algebra ℂ A] (x : P → A) :
    (∑ i, (x i - (1 / 2 : ℂ) • (1 : A))) =
      (∑ i, x i) - ((Fintype.card P : ℂ) / 2) • (1 : A) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [show (Fintype.card P : ℂ) * (1 / 2 : ℂ) = (Fintype.card P : ℂ) / 2 by ring]

theorem block_polynomial {A : Type} [Ring A] [Algebra ℂ A] (D : A) (p : ℂ) :
    (D - (p / 2) • (1 : A)) * (D - (p / 2) • (1 : A)) +
      p • (D - (p / 2) • (1 : A)) + (p / 4) • (1 : A) =
      D * D - (p * (p - 1) / 4) • (1 : A) := by
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
  module

end BMSZ.Theory.Paper.JAMS.Minimal
