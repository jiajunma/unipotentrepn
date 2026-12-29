import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-! # The trace Casimir and the real matrix units in size two -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix

theorem casimir_vector {V : Type} [AddCommGroup V] [Module ℂ V] (x y z t v : V)
    (hc : x + y + (z + t) = (-1 / 2 : ℂ) • v) :
    (2 : ℂ) • (x + t) + (2 : ℂ) • (y - z) + (4 : ℂ) • z = -v := by
  calc
    (2 : ℂ) • (x + t) + (2 : ℂ) • (y - z) + (4 : ℂ) • z =
        (2 : ℂ) • (x + y + (z + t)) := by module
    _ = (2 : ℂ) • ((-1 / 2 : ℂ) • v) := by rw [hc]
    _ = -v := by module

theorem rotation_units :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℝ) - (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

theorem lower_single :
    (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

end BMSZ.Theory.Paper.JAMS.RankTwo
