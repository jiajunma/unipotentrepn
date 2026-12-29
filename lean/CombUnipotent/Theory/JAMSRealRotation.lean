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

theorem rotation_product (s t : ℝ) :
    !![Real.cos (s + t), Real.sin (s + t); -Real.sin (s + t), Real.cos (s + t)] = !![Real.cos s, Real.sin s; -Real.sin s, Real.cos s] * !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := by
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_add, Real.sin_add] <;> ring

theorem diagonal_tangent (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ (!![Real.exp t, 0; 0, Real.exp (-t)] : Matrix (Fin 2) (Fin 2) ℝ) i j) ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j) 0 := by
  have hpos : HasDerivAt (fun t : ℝ => Real.exp t) 1 0 := by
    simpa using Real.hasDerivAt_exp 0
  have hneg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).neg.exp
  fin_cases i <;> fin_cases j
  · simpa using hpos
  · simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  · simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  · simpa using hneg

end BMSZ.Theory.Paper.JAMS.RankTwo
