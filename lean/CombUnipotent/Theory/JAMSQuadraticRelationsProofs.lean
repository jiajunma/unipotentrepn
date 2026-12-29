import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # The shifted square and upper triangular relations in a left ideal -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Quadratic
open Finset

theorem later_diagonal {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) :
    (∑ j : Fin n, if i < j then μ i else 0) = ((n : ℂ) - 1 - 2 * (i.val : ℂ) + i.val) * μ i := by
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun j : Fin n => i < j) = Finset.Ioi i := by
    ext j
    simp
  rw [h, Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul]
  have hn : 1 ≤ n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i.val)) i.isLt
  have hi : i.val ≤ n - 1 := (Nat.le_sub_iff_add_le hn).2 i.isLt
  rw [Nat.cast_sub hi, Nat.cast_sub hn, Nat.cast_one]
  ring

theorem weighted_differences {n : ℕ} (μ : Fin n → ℂ) :
    (∑ i, ∑ j, if i < j then μ i - μ j else 0) = (∑ i, ∑ j, if i < j then μ i else 0) - (∑ j, ∑ i, if i < j then μ j else 0) := by
  have swap (f : Fin n → Fin n → ℂ) (s : Finset (Fin n)) :
      (∑ i ∈ s, ∑ j, f i j) = ∑ j, ∑ i ∈ s, f i j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, Finset.sum_add_distrib, ih]
  rw [← swap (fun i j => if i < j then μ j else 0) Finset.univ,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp [h]

theorem left_scalar_square {R : Type} [Ring R] [Algebra ℂ R] (I : Submodule R R) (x : R)
    (c : ℂ) (hx : x - algebraMap ℂ R c ∈ I) :
    x * x - algebraMap ℂ R (c ^ 2) ∈ I := by
  have h₁ : x * (x - algebraMap ℂ R c) ∈ I := I.smul_mem x hx
  have h₂ : algebraMap ℂ R c * (x - algebraMap ℂ R c) ∈ I :=
    I.smul_mem (algebraMap ℂ R c) hx
  rw [mul_sub] at h₁
  rw [mul_sub, Algebra.commutes c x] at h₂
  have h := I.add_mem h₁ h₂
  rw [sub_add_sub_cancel] at h
  rw [map_pow, pow_two]
  exact h

end BMSZ.Theory.Paper.JAMS.Quadratic
