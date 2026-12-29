import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The conjugated split diagonal and the real determinant -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix
open scoped ComplexConjugate

theorem real_determinant_one_lift (A : Matrix (Fin 2) (Fin 2) ℝ) (hd : A.det = 1) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℝ, g.val = A := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A ?_, ?_⟩
  · rw [hd]
    exact one_ne_zero
  · rfl

theorem real_cast_continuity :
    Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ (Matrix.of (fun i j ↦ (A i j : ℂ)))) := by
  apply continuous_matrix
  intro i j
  exact Complex.continuous_ofReal.comp (continuous_apply_apply i j)

end BMSZ.Theory.Paper.JAMS.RankTwo
