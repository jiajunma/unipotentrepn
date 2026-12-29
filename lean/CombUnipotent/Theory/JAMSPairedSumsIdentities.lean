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

theorem sum_pair_duplicate {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [AddCommGroup A]
    (b : Equiv.Perm ι) (F : ι → ι → A) :
    (∑ i, ∑ j, (F i j + F i (b j))) = (∑ i, ∑ j, F i j) + ∑ i, ∑ j, F i j := by
  have h : (∑ i, ∑ j, F i (b j)) = ∑ i, ∑ j, F i j :=
    Finset.sum_congr rfl fun i _ => Equiv.sum_comp b (F i)
  simp_rw [Finset.sum_add_distrib]
  rw [h]

theorem sum_swap_duplicate {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [AddCommGroup A]
    (F : ι → ι → A) :
    (∑ i, ∑ j, (F i j + F j i)) = (∑ i, ∑ j, F i j) + ∑ i, ∑ j, F i j := by
  simp_rw [sum_add_distrib]
  congr 1
  exact Finset.sum_comm

theorem cancel_additive_double {A : Type} [AddCommGroup A] [Module ℂ A] {x y : A}
    (h : x+x = y+y) :
    x = y := by
  apply smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0)
  simpa only [two_smul] using h

theorem paired_reversal {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [Ring A]
    [Algebra ℂ A] (b : Equiv.Perm ι) (hb : ∀ i, b (b i) = i) (s : ι → ℂ)
    (hs : ∀ i, s (b i) = -s i) (T : ι → ι → A) (i j : ι) :
    (s i * s (b j)) • (T i (b j) * T (b i) (b (b j))) = -((s i * s j) • (T i (b j) * T (b i) j)) := by rw [hs, hb, mul_neg, neg_smul]

end BMSZ.Theory.Paper.JAMS.Minimal
