import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The period and quarter turn of the real rotation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix
open scoped Real

theorem rotation_quarter :
    !![Real.cos (Real.pi / 2), Real.sin (Real.pi / 2); -Real.sin (Real.pi / 2), Real.cos (Real.pi / 2)] = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

end BMSZ.Theory.Paper.JAMS.RankTwo
