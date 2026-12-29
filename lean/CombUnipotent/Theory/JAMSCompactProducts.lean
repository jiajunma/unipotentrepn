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

theorem compact_two_squares {A : Type} [Ring A] [Algebra ℂ A] (x y : A) :
    (x - y) * (x - y) + (Complex.I • (x + y)) * (Complex.I • (x + y)) = (-2 : ℂ) • (x*y+y*x) := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_smul, one_smul, two_smul]
  noncomm_ring

theorem shifted_trace_sum {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [Ring A]
    [Algebra ℂ A] (E : ι → A) (h : ∑ i, E i = 0) :
    (∑ i, (E i - (1 / 2 : ℂ) • (1 : A))) = (-(Fintype.card ι : ℂ) / 2) • (1 : A) := by
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, zero_sub,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  module

theorem contracted_square_value {A : Type} [Ring A] [Algebra ℂ A] (n : ℕ) (c : ℂ) (x : A)
    (h : x = (c • (1 : A) - ((n : ℂ)/4) • (1 : A)) + (c • (1 : A) - ((n : ℂ)/4) • (1 : A))) :
    (-2 : ℂ) • (x + x) = (2 * (n : ℂ) - 8 * c) • (1 : A) := by
  rw [h]
  module

end BMSZ.Theory.Paper.JAMS.Minimal
