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

theorem exp_inverse_deriv {n : ℕ} (A : Mat n) :
    HasDerivAt (fun t : ℂ ↦ (unitExp (t • A)).inv) (-A) 0 := by
  have h : (fun t : ℂ ↦ (unitExp (t • A)).inv) =
      (fun t : ℂ ↦ (unitExp (t • (-A))).val) := by
    funext t
    rw [exp_negative_inverse, smul_neg]
  rw [h]
  exact unit_exp_deriv_line (-A)

theorem conjugate_deriv {n : ℕ} (A B : Mat n) {p q : ℂ → Mat n} (hp : HasDerivAt p A 0) (hq :
    HasDerivAt q (-A) 0) (hp0 : p 0 = 1) (hq0 : q 0 = 1) :
    HasDerivAt (fun t ↦ p t * B * q t) (A * B - B * A) 0 := by
  simpa only [hp0, hq0, mul_one, one_mul, mul_neg, sub_eq_add_neg] using!
    (hp.mul_const B).fun_mul hq

theorem linear_full_matrix {n : ℕ} (x : Mat n) :
    x ∈ skewAdjointMatricesLieSubalgebra (Family.linear.gram n) := by
  have hg : Family.linear.gram n = 0 := by
    ext i j
    simp [Family.gram]
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change xᵀ * Family.linear.gram n = Family.linear.gram n * (-x)
  rw [hg, mul_zero, zero_mul]

theorem exp_preserves_gram {f : Family} {n : ℕ} (x : f.Lie n) :
    (unitExp x.val).valᵀ * f.gram n * (unitExp x.val).val = f.gram n := by
  letI : NormedAlgebra ℚ (Mat n) := NormedAlgebra.restrictScalars ℚ ℂ (Mat n)
  have hx := x.property
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hx
  change x.valᵀ * f.gram n = f.gram n * (-x.val) at hx
  have h : SemiconjBy (f.gram n) x.val (-x.valᵀ) := by
    change f.gram n * x.val = (-x.valᵀ) * f.gram n
    rw [neg_mul, hx, mul_neg, neg_neg]
  have he := h.exp_neg_mul_mul_exp_eq_self
  rw [neg_neg] at he
  change (NormedSpace.exp x.val)ᵀ * f.gram n * NormedSpace.exp x.val = f.gram n
  rw [← Matrix.exp_transpose x.val]
  exact he

end BMSZ.Theory.Paper.JAMS.Family
