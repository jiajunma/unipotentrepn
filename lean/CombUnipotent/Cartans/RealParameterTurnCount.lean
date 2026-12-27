import CombUnipotent.Cartans.RealMatrixPacketChamber

/-! # Counting imaginary directions that change under a cross action -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands.Chamber
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Roots OAI.Saxl
variable {m n : ℕ}

def change (x y : ℤˣ) : ℕ := if x = y then 0 else 1

theorem change_sign (x y : ℤˣ) : (-1 : ℂ) ^ change x y = sign x * sign y := by
  rcases Int.units_eq_one_or x with hx|hx <;>
    rcases Int.units_eq_one_or y with hy|hy <;> norm_num [change,sign,hx,hy]

variable {t s r : ℕ} {A : Type} (o : Axis t s r A ≃ Fin n)
  (q v : SignedPerm (Axis t s r A))

def axisChanges := ∑ i : Fin (s+r), change (unitSign q (slot i)) (unitSign v (slot i))

def pairChanges := ∑ i : Fin t, change (paired o q i) (paired o v i)

def bothChanges (i j : Fin (s+r)) :=
  change (direction o q true (slot i) (slot j)) (direction o v true (slot i) (slot j)) +
  change (direction o q false (slot i) (slot j)) (direction o v false (slot i) (slot j))

def longChanges := ∑ j, ∑ i ∈ Iio j, bothChanges o q v i j

def changes (axial : Bool) :=
  pairChanges o q v + (longChanges o q v + if axial then axisChanges q v else 0)

theorem axis_changes : (-1 : ℂ) ^ axisChanges q v = axisProduct q * axisProduct v := by
  rw [axisChanges, ← prod_pow_eq_pow_sum]
  simp only [change_sign, prod_mul_distrib, axisProduct]

theorem pair_changes : (-1 : ℂ) ^ pairChanges o q v = pairProduct o q * pairProduct o v := by
  rw [pairChanges, ← prod_pow_eq_pow_sum]
  simp only [change_sign, prod_mul_distrib, pairProduct]

theorem both_changes (i j : Fin (s+r)) : (-1 : ℂ) ^ bothChanges o q v i j =
    comparePair o q i j * comparePair o v i j := by
  rw [bothChanges, pow_add, change_sign, change_sign, mul_mul_mul_comm]
  rfl

theorem long_changes : (-1 : ℂ) ^ longChanges o q v = longProduct o q * longProduct o v := by
  rw [longChanges]
  simp only [← prod_pow_eq_pow_sum, both_changes, prod_mul_distrib, longProduct]

theorem changes_eq (axial : Bool) :
    (-1 : ℂ) ^ changes o q v axial = orientation o q axial * orientation o v axial := by
  rw [changes, pow_add, pow_add, pair_changes, long_changes, orientation, orientation]
  cases axial <;> simp only [Bool.false_eq_true,↓reduceIte,pow_zero,axis_changes] <;> ring

end BMSZ.Counting.CartanB.Langlands.Chamber
