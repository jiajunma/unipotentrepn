import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.NoncommRing

/-! # Pivots and column operations over a division ring -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Elimination
open Matrix

theorem column_product {ι R : Type} [Fintype ι] [DecidableEq ι] [DivisionRing R]
    (A B : Matrix ι ι R) (i j : ι) (hj : ∀ k, k ≠ j → A k j = 0) :
    (B * A) i j = B i j * A j j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single j ?_ ?_
  · intro b _ hb
    simp only [hj b hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem shear_square {ι R : Type} [Fintype ι] [DecidableEq ι] [DivisionRing R] (i : ι)
    (v : ι → R) (hv : v i = 0) :
    (Matrix.of fun r j ↦ if j = i then v r else (0 : R)) * (Matrix.of fun r j ↦ if j = i then v r else (0 : R)) = 0 := by
  apply Matrix.ext
  intro r c
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases h : k = i
  · simp [Matrix.of_apply, h, hv]
  · simp [Matrix.of_apply, h]

theorem diagonal_of_clean {ι R : Type} [Fintype ι] [DecidableEq ι] [DivisionRing R]
    (A : Matrix ι ι R) (h : ∀ j k, k ≠ j → A k j = 0) :
    A = Matrix.diagonal (fun j ↦ A j j) := by
  ext k j
  by_cases hkj : k = j
  · subst hkj
    simp
  · rw [h j k hkj, Matrix.diagonal_apply_ne _ hkj]

theorem square_zero_add {A : Type} [Ring A] (x y : A) (h : x * y = 0) :
    (1 + x) * (1 + y) = 1 + (x + y) := by
  calc
    (1 + x) * (1 + y) = 1 + (x + y) + x * y := by noncomm_ring
    _ = 1 + (x + y) := by rw [h, add_zero]

end BMSZ.Theory.Paper.JAMS.Elimination
