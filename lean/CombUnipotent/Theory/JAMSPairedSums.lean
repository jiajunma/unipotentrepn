import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Contractions indexed by the two halves of a symplectic basis -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Finset

theorem sum_reverse_duplicate {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type}
    [AddCommGroup A] (b : Equiv.Perm ι) (F : ι → ι → A) :
    (∑ i, ∑ j, (F i j + F (b j) (b i))) = (∑ i, ∑ j, F i j) + ∑ i, ∑ j, F i j := by
  have h : (∑ i, ∑ j, F (b j) (b i)) = ∑ i, ∑ j, F i j := by
    rw [Finset.sum_comm]
    calc
      (∑ j, ∑ i, F (b j) (b i)) = ∑ j, ∑ i, F (b j) i := by
        apply Finset.sum_congr rfl
        intro j _
        exact Equiv.sum_comp b (F (b j))
      _ = ∑ i, ∑ j, F i j :=
        Equiv.sum_comp b (fun i ↦ ∑ j, F i j)
  simp only [Finset.sum_add_distrib]
  rw [h]

theorem paired_sign_square {ι : Type} (s : ι → ℂ) (hsq : ∀ i, s i * s i = 1) (i j : ι) :
    (s i * s j) * (s j * s i) = 1 := by
  calc
    (s i * s j) * (s j * s i) = (s i * s i) * (s j * s j) := by ring
    _ = 1 := by rw [hsq i, hsq j, one_mul]

theorem paired_diagonal_sum {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [AddCommGroup A]
    (F : ι → ι → A) (b : Equiv.Perm ι) (h : (∑ i, F i i) = 0) :
    (∑ i, F (b i) (b i)) = 0 := by exact (Equiv.sum_comp b (fun i ↦ F i i)).trans h

end BMSZ.Theory.Paper.JAMS.Minimal
