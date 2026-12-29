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

theorem diagonal_quarters {P : Type} [Fintype P] [DecidableEq P] {A : Type} [Ring A]
    [Algebra ℂ A] :
    (∑ i : P, ∑ j : P, if i = j then (1 / 4 : ℂ) • (1 : A) else 0) =
      ((Fintype.card P : ℂ) / 4) • (1 : A) := by
  calc
    _ = ∑ _i : P, (1 / 4 : ℂ) • (1 : A) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp
      · intro b hb hbi
        have h : i ≠ b := fun hib => hbi hib.symm
        simp [h]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1 <;> ring

theorem indexed_diagonal {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [DecidableEq ι]
    {A : Type} [Ring A] [Algebra ℂ A] (a : P → ι) (ha : Function.Injective a) :
    (∑ i, ∑ j, if a i = a j then (1 / 4 : ℂ) • (1 : A) else 0) =
      ∑ i : P, ∑ j : P, if i = j then (1 / 4 : ℂ) • (1 : A) else 0 := by simp_rw [ha.eq_iff]

theorem cross_polynomial {A : Type} [Ring A] [Algebra ℂ A] (D : A) (p q : ℂ) :
    (D - (p / 2) • (1 : A)) * (-D - (q / 2) • (1 : A)) +
      q • (D - (p / 2) • (1 : A)) =
      -((D - (p / 2) • (1 : A)) * (D - (q / 2) • (1 : A))) := by
  simp only [sub_mul, mul_sub, add_mul, mul_add, mul_neg, neg_mul,
    smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
  module

end BMSZ.Theory.Paper.JAMS.Minimal
