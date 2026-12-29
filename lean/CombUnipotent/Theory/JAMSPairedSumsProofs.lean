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

theorem sum_negative_diagonals {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type}
    [AddCommGroup A] (b : Equiv.Perm ι) (F : ι → ι → A) :
    (∑ i, ∑ j, (-(if j = b i then F i i else 0) - (if j = i then F i i else 0))) = -(∑ i, F i i) - ∑ i, F i i := by
  simp [Finset.sum_sub_distrib, Finset.sum_neg_distrib]

theorem signed_diagonal_correction {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type}
    [AddCommGroup A] [Module ℂ A] (b : Equiv.Perm ι) (hb : ∀ i, b (b i) = i) (s : ι → ℂ)
    (hs : ∀ i, s (b i) = -s i) (hsq : ∀ i, s i * s i = 1) (F : ι → ι → A) (i j : ι) :
    (s i * s j) • ((if j = b i then F i (b j) else 0) - (if b j = b i then F i j else 0)) = -(if j = b i then F i i else 0) - (if j = i then F i i else 0) := by
  simp only [b.injective.eq_iff, smul_sub]
  congr 1
  · by_cases h : j = b i
    · subst j
      simp only [if_pos rfl, hb i, hs i, mul_neg, hsq i, neg_smul, one_smul]
    · simp only [if_neg h, smul_zero, neg_zero]
  · by_cases h : j = i
    · subst j
      simp only [if_pos rfl, hsq i, one_smul]
    · simp only [if_neg h, smul_zero]

end BMSZ.Theory.Paper.JAMS.Minimal
