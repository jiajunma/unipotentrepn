import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Scalar matrices and cancellation in the two coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.ScalarCircle
open Matrix
open scoped ComplexConjugate

theorem scalar_as_smul {ι : Type} [DecidableEq ι] [Fintype ι] (z : ℂ) :
    Matrix.scalar ι z = z • (1 : Matrix ι ι ℂ) := by
  ext i j
  by_cases h : i = j <;>
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, h]

theorem scalar_reindex {ι : Type} [DecidableEq ι] [Fintype ι] {κ : Type} [DecidableEq κ]
    [Fintype κ] (e : ι ≃ κ) (z : ℂ) :
    Matrix.reindex e e (Matrix.scalar ι z) = Matrix.scalar κ z := by
  apply Matrix.ext
  intro i j
  change Matrix.scalar ι z (e.symm i) (e.symm j) = Matrix.scalar κ z i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, e.symm.injective.eq_iff]

theorem circle_matrix_continuous {ι : Type} [DecidableEq ι] [Fintype ι] :
    Continuous (Matrix.scalar ι : ℂ → Matrix ι ι ℂ) := by
  apply continuous_matrix
  intro i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    exact continuous_id
  · simp only [Matrix.scalar_apply, Matrix.diagonal_apply, if_neg h]
    exact continuous_const

theorem scalar_det_cancel {ι : Type} [DecidableEq ι] [Fintype ι] (x y : (Matrix ι ι ℂ)ˣ)
    (h : x.val.det = y.val.det) :
    (x⁻¹ * y).val.det = 1 := by
  rw [Units.val_mul, Matrix.det_mul, ← h, ← Matrix.det_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]

end BMSZ.Theory.Paper.JAMS.ScalarCircle
