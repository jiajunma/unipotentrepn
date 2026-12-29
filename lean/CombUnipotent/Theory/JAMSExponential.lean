import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Analytic.UnitLocal
import CombUnipotent.Analytic.UnitLines
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Exponential curves in every complex isometry group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Analytic
open scoped Matrix.Norms.Operator

theorem exp_negative_inverse {n : ℕ} (A : Mat n) :
    (unitExp A).inv = (unitExp (-A)).val := by
  have h : unitExp A * unitExp (-A) = 1 := by
    rw [← unit_exp_add (Commute.refl A).neg_right, add_neg_cancel, unit_exp_zero]
  have hv : (unitExp A).val * (unitExp (-A)).val = 1 := by
    exact congrArg Units.val h
  calc
    (unitExp A).inv = (unitExp A).inv * 1 := (mul_one _).symm
    _ = (unitExp A).inv * ((unitExp A).val * (unitExp (-A)).val) := by rw [hv]
    _ = ((unitExp A).inv * (unitExp A).val) * (unitExp (-A)).val :=
      (mul_assoc _ _ _).symm
    _ = (unitExp (-A)).val := by rw [(unitExp A).inv_val, one_mul]

theorem linear_full_group {n : ℕ} (g : (Mat n)ˣ) :
    g.valᵀ * Family.linear.gram n * g.val = Family.linear.gram n := by
  have h : Family.linear.gram n = 0 := by
    ext i j
    simp [Family.gram]
  simp [h]

end BMSZ.Theory.Paper.JAMS.Family
