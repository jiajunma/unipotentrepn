import CombUnipotent.Theory.JAMSShearPath
import CombUnipotent.Theory.JAMSMatrixFlow
import CombUnipotent.Theory.JAMSRealRotation
import CombUnipotent.Theory.JAMSRealRotationProofs
import CombUnipotent.Theory.JAMSRealRotationIdentities
import CombUnipotent.Theory.JAMSSplitAdjoint
import CombUnipotent.Theory.JAMSSplitAdjointProofs
import CombUnipotent.Theory.JAMSRealPeriod
import CombUnipotent.Theory.JAMSRealPeriodProofs

/-! # Four one-parameter subgroups of the real general linear group in size two -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Analysis Matrix Elimination
open scoped Real

def rotGL (t : ℝ) : RealGL 2 :=
  GeneralLinearGroup.mkOfDetNeZero
    !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] (by rw [rotation_det] <;> exact one_ne_zero)

def torusGL : ℝ → RealGL 2 := diagonalPath ℝ ![1, -1]

def lowGL : ℝ → RealGL 2 := shearPath !![0, 0; 1, 0] matrix_unit_square

def upGL : ℝ → RealGL 2 := shearPath !![0, 1; 0, 0] upper_unit_square

theorem rot_val (t : ℝ) :
    (rotGL t).val = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := rfl

theorem rot_direction : OpenCell.Compact.Direction rotGL := by
  have h0 : rotGL 0 = 1 := Units.ext rotation_zero
  have ha (s t : ℝ) : rotGL (s + t) = rotGL s * rotGL t :=
    Units.ext (rotation_product s t)
  have hi (s : ℝ) : (rotGL s)⁻¹ = rotGL (-s) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← ha, add_neg_cancel, h0]
  refine ⟨Units.continuous_iff.mpr ⟨rotation_continuous, ?_⟩, h0, ha⟩
  change Continuous (fun t ↦ ((rotGL t)⁻¹).val)
  simp_rw [hi]
  exact rotation_continuous.comp continuous_neg

theorem rot_periodic : Function.Periodic rotGL (2 * π) :=
  fun t ↦ Units.ext (rotation_period t)

theorem torus_direction : OpenCell.Compact.Direction torusGL :=
  diagonal_direction ℝ ![1, -1]

theorem low_direction : OpenCell.Compact.Direction lowGL :=
  shear_direction _ matrix_unit_square

theorem up_direction : OpenCell.Compact.Direction upGL :=
  shear_direction _ upper_unit_square

theorem torus_val (t : ℝ) : (torusGL t).val = !![Real.exp t, 0; 0, Real.exp (-t)] :=
  split_entry_diagonal t

theorem low_val (t : ℝ) : (lowGL t).val = !![1, 0; t, 1] :=
  lower_entry_matrix t

theorem up_val (t : ℝ) : (upGL t).val = !![1, t; 0, 1] := by
  change (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • !![0, 1; 0, 0] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, smul_eq_mul]

theorem torus_height (t : ℝ) (ht : 0 ≤ t) :
    height realMatrix (torusGL t) ≤ 5 * Real.exp t := by
  simp only [height, inverse_direction torus_direction, realMatrix, Matrix.of_apply,
    torus_val, neg_neg, Complex.norm_real]
  exact split_height_bound t ht

end BMSZ.Theory.Paper.JAMS.RankTwo
