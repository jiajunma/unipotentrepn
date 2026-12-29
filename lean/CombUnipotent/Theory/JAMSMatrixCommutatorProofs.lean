import Mathlib.Data.Matrix.Basis
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! # Matrix units and the two contractions in the quadratic commutator -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Quadratic
open Matrix

theorem diagonal_unit_sum (n : ℕ) :
    (∑ i : Fin n, Matrix.single i i (1 : ℂ)) = 1 := by
  apply Matrix.sum_single_one

theorem commutator_product {R : Type} [Ring R] (x u v : R) :
    x * (u * v) - (u * v) * x = (x * u - u * x) * v + u * (x * v - v * x) := by
  noncomm_ring

theorem column_contraction {R : Type} [Ring R] {n : ℕ} (E : Fin n → Fin n → R) (a b : Fin n) :
    (∑ i, ∑ j, E i j * ((if b = j then E a i else 0) - (if i = a then E j b else 0))) = (∑ i, E i b * E a i) - ∑ j, E a j * E j b := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  apply congrArg₂ (fun x y : R => x - y)
  · simp [mul_ite]
  · rw [Finset.sum_comm]
    simp [mul_ite]

theorem commute_sum_of_differences {R : Type} [Ring R] {n : ℕ} (x : R) (p : Fin n → Fin n → R)
    (h : (∑ i, ∑ j, (x * p i j - p i j * x)) = 0) :
    x * (∑ i, ∑ j, p i j) = (∑ i, ∑ j, p i j) * x := by
  apply sub_eq_zero.mp
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] using h

end BMSZ.Theory.Paper.JAMS.Quadratic
