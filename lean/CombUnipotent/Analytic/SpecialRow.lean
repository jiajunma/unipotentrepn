import CombUnipotent.Analytic.SpecialRetraction

/-! # Determinant splitting by row rescaling -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix.SpecialLinearGroup

theorem det_step_value {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (z : ℂ) :
    (detStep i z).det = z := by
  simp [detStep, Matrix.det_diagonal]

theorem det_step_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)  :
    detStep i 1 = 1 := by simp [detStep, Matrix.diagonal_one]

theorem det_step_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (z w : ℂ) :
    detStep i (z * w) = detStep i z * detStep i w := by
  unfold detStep
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

theorem det_step_change_row {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (z : ℂ) (A : Matrix ι ι
    ℂ) (j k : ι) :
    (detStep i z * A) j k = if j = i then z * A j k else A j k := by
  simp only [detStep, Matrix.diagonal_mul]
  split_ifs <;> simp

theorem special_row_det {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (g :
    Matrix.GeneralLinearGroup ι ℂ) :
    (specialRow i g).det = 1 := by
  calc
    (specialRow i g).det = g.inv.det * g.val.det := by
      unfold specialRow detStep
      rw [Matrix.det_mul, Matrix.det_diagonal]
      simp
    _ = (g.inv * g.val).det := by rw [Matrix.det_mul]
    _ = 1 := by rw [g.inv_val, Matrix.det_one]

theorem special_row_restrict {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (s :
    Matrix.SpecialLinearGroup ι ℂ) :
    specialRow i (toGL s) = s.val := by
  change detStep i (s⁻¹).val.det * s.val = s.val
  rw [(s⁻¹).property]
  simp [detStep, Matrix.diagonal_one]

theorem special_row_recover {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (g :
    Matrix.GeneralLinearGroup ι ℂ) :
    detStep i g.val.det * specialRow i g = g.val := by
  unfold specialRow
  rw [← mul_assoc]
  unfold detStep
  rw [Matrix.diagonal_mul_diagonal]
  refine (congrArg (fun M : Matrix ι ι ℂ => M * g.val) ?_).trans (one_mul g.val)
  apply Matrix.diagonal_eq_one.mpr
  funext j
  change (if j = i then g.val.det else 1) * (if j = i then g.inv.det else 1) = 1
  by_cases hji : j = i
  · simp only [if_pos hji]
    rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
  · simp [hji]

theorem special_row_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (g :
    Matrix.GeneralLinearGroup ι ℂ) (j k : ι) :
    specialRow i g j k = if j = i then (g.val.det)⁻¹ * g.val j k else g.val j k := by
  have hprod : g.inv.det * g.val.det = 1 := by
    rw [← Matrix.det_mul, g.inv_val, Matrix.det_one]
  have hd : g.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  have hdet : g.inv.det = (g.val.det)⁻¹ := by
    apply mul_right_cancel₀ hd
    rw [hprod, inv_mul_cancel₀ hd]
  by_cases h : j = i <;>
    simp [specialRow, detStep, Matrix.diagonal_mul, hdet, h]

theorem det_step_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)  :
    Continuous (detStep i) := by
  unfold detStep
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp only [if_pos h]
    exact continuous_id
  · simp only [if_neg h]
    exact continuous_const

end BMSZ.Counting.Analytic
