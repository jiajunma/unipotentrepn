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

theorem diagonal_subtraction {A : Type} [Ring A] [Algebra ℂ A] (x y : A) :
    x*y - (x - (1 / 2 : ℂ) • (1 : A)) * (y - (1 / 2 : ℂ) • (1 : A)) = (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • y - (1 / 4 : ℂ) • (1 : A) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one]
  module

theorem contracted_shift_value {A : Type} [Ring A] [Algebra ℂ A] {x : A} (n : ℕ)
    (h : x - -((-(n : ℂ) / 2) • (1 : A)) = (-(n : ℂ) / 4) • (1 : A)) :
    x = ((n : ℂ) / 4) • (1 : A) := by
  rw [sub_eq_iff_eq_add, ← neg_smul, ← add_smul] at h
  rw [h]
  congr 1
  ring

end BMSZ.Theory.Paper.JAMS.Minimal
