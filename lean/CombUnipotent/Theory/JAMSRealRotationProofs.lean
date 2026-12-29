import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Real rotation and shear curves and their tangents -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix
open scoped Real

theorem rotation_zero :
    !![Real.cos 0, Real.sin 0; -Real.sin 0, Real.cos 0] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [Matrix.one_fin_two, Real.sin_zero, Real.cos_zero]

theorem rotation_continuous :
    Continuous (fun t : ℝ ↦ !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t]) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem rotation_tangent (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ (!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] : Matrix (Fin 2) (Fin 2) ℝ) i j) ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j) 0 := by
  fin_cases i <;> fin_cases j
  · simpa using Real.hasDerivAt_cos 0
  · simpa using Real.hasDerivAt_sin 0
  · simpa using! (Real.hasDerivAt_sin 0).neg
  · simpa using Real.hasDerivAt_cos 0

theorem lower_tangent (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ (!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j) ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j) 0 := by
  fin_cases i <;> fin_cases j
  · exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact hasDerivAt_id' (0 : ℝ)
  · exact hasDerivAt_const (0 : ℝ) (1 : ℝ)

end BMSZ.Theory.Paper.JAMS.RankTwo
