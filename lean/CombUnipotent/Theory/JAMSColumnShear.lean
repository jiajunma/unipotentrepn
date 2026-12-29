import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.NoncommRing

/-! # Pivots and column operations over a division ring -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Elimination
open Matrix

theorem diagonal_ne_zero {ι R : Type} [Fintype ι] [DecidableEq ι] [DivisionRing R]
    (A B : Matrix ι ι R) (h : B * A = 1) (i : ι) (hi : ∀ k, k ≠ i → A k i = 0) :
    A i i ≠ 0 := by
  intro hai
  have hcol : ∀ k, A k i = 0 := by
    intro k
    by_cases hk : k = i
    · subst k
      exact hai
    · exact hi k hk
  have hentry := congrArg (fun M : Matrix ι ι R => M i i) h
  have hzero : (B * A) i i = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hcol k, mul_zero]
  have hval : (0 : R) = 1 := by
    calc
      (0 : R) = (B * A) i i := hzero.symm
      _ = (1 : Matrix ι ι R) i i := hentry
      _ = 1 := by simp
  exact zero_ne_one hval

theorem shear_mul {ι R : Type} [Fintype ι] [DecidableEq ι] [DivisionRing R] (i : ι) (v : ι → R)
    (A : Matrix ι ι R) (k j : ι) :
    ((1 + (Matrix.of fun r j ↦ if j = i then v r else (0 : R))) * A) k j = A k j + v k * A i j := by
  rw [add_mul, one_mul, Matrix.add_apply]
  congr 1
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [Matrix.of_apply]
  · intro b _ hbi
    simp [Matrix.of_apply, hbi]
  · simp

theorem clear_column_entry {ι R : Type} [Fintype ι] [DecidableEq ι] [DivisionRing R] (i k : ι)
    (A : Matrix ι ι R) (hi : A i i ≠ 0) (hk : k ≠ i) :
    ((1 + Matrix.of (fun r j ↦ if j = i then (if r = i then 0 else -A r i * (A i i)⁻¹) else (0 : R))) * A) k i = 0 := by
  rw [add_mul, one_mul]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, if_neg hk, mul_assoc, inv_mul_cancel₀ hi, mul_one, add_neg_cancel]
  · intro b _ hbi
    simp [hbi]
  · intro h
    exact (h (Finset.mem_univ i)).elim

end BMSZ.Theory.Paper.JAMS.Elimination
