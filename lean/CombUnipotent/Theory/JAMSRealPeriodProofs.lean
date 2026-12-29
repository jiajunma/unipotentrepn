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

theorem rotation_period (s : ℝ) :
    !![Real.cos (s + 2 * Real.pi), Real.sin (s + 2 * Real.pi); -Real.sin (s + 2 * Real.pi), Real.cos (s + 2 * Real.pi)] = !![Real.cos s, Real.sin s; -Real.sin s, Real.cos s] := by rw [Real.cos_periodic s, Real.sin_periodic s]

end BMSZ.Theory.Paper.JAMS.RankTwo
