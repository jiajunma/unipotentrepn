import Mathlib.Data.Matrix.Basis
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! # Matrix units and the two contractions in the quadratic commutator -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Quadratic
open Matrix

theorem matrix_unit_product {n : ℕ} (i j : Fin n) (k l : Fin n) :
    Matrix.single i j (1 : ℂ) * Matrix.single k l 1 = if j = k then Matrix.single i l 1 else 0 := by
  by_cases h : j = k
  · subst k
    simp [Matrix.single_mul_single_same]
  · simp [Matrix.single_mul_single_of_ne, h]

theorem row_contraction {R : Type} [Ring R] {n : ℕ} (E : Fin n → Fin n → R) (a b : Fin n) :
    (∑ i, ∑ j, ((if b = i then E a j else 0) - (if j = a then E i b else 0)) * E j i) = (∑ j, E a j * E j b) - ∑ i, E i b * E a i := by
  classical
  simp_rw [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp

end BMSZ.Theory.Paper.JAMS.Quadratic
