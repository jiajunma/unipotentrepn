import CombUnipotent.Theory.JAMSPacket
import CombUnipotent.Theory.JAMSScalarPaths
import CombUnipotent.Theory.JAMSScalarPathsProofs

/-! # The positive scalar subgroup in the two defining matrix representations -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.SplitCenter

open Matrix Analysis

/-- A real one-parameter subgroup, including the rank-zero case. -/
def dilation (R : Type) [Ring R] [Algebra ℝ R] (n : ℕ) (t : ℝ) : GL (Fin n) R :=
  Matrix.GeneralLinearGroup.scalar (Fin n)
    (Units.map (algebraMap ℝ R).toMonoidHom (Units.mk0 (Real.exp t) (Real.exp_pos t).ne'))

theorem dilation_val (R : Type) [Ring R] [Algebra ℝ R] (n : ℕ) (t : ℝ) :
    (dilation R n t).val = Matrix.scalar (Fin n) (algebraMap ℝ R (Real.exp t)) := rfl

theorem dilation_direction (R : Type) [Ring R] [Algebra ℝ R] [TopologicalSpace R]
    [ContinuousSMul ℝ R] (n : ℕ) : OpenCell.Compact.Direction (dilation R n) := by
  constructor
  · have ha := continuous_algebraMap ℝ R
    apply Units.continuous_iff.mpr
    exact ⟨(scalar_continuous (n := n)).comp (ha.comp Real.continuous_exp),
      (scalar_continuous (n := n)).comp
        (ha.comp (Real.continuous_exp.inv₀ fun t ↦ (Real.exp_pos t).ne'))⟩
  · apply Units.ext
    rw [dilation_val, Real.exp_zero, map_one, map_one, Units.val_one]
  · intro s t
    apply Units.ext
    rw [Units.val_mul, dilation_val, dilation_val, dilation_val, Real.exp_add, map_mul, map_mul]

theorem real_dilation_entry {n : ℕ} (t : ℝ) (i j : Fin n) :
    realMatrix (dilation ℝ n t) i j = (Real.exp t : ℂ) * (1 : Mat n) i j := by
  by_cases h : i = j <;>
    simp [realMatrix, dilation_val, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, h]

/-- Real scalars occupy both complex diagonal blocks of the quaternionic matrix. -/
theorem quaternion_dilation_entry {n : ℕ} (t : ℝ) (i j : Fin (n + n)) :
    quaternionMatrix (dilation (Quaternion ℝ) n t) i j =
      (Real.exp t : ℂ) * (1 : Mat (n + n)) i j := by
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  simp only [quaternionMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, e,
    Equiv.symm_apply_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
  rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
    simp [dilation_val, Matrix.scalar_apply, Matrix.diagonal_apply, h, -Complex.ofReal_exp] <;>
    apply Complex.ext <;> simp [-Complex.ofReal_exp]

end BMSZ.Theory.Paper.JAMS.SplitCenter
