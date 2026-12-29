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

theorem rotation_bracket {V : Type} [AddCommGroup V] [Module ℂ V] (E F : Module.End ℂ V)
    (v : V) :
    (E - F) (E v) - E ((E - F) v) = E (F v) - F (E v) := by
  simp only [LinearMap.sub_apply, map_sub]
  abel

theorem upper_single :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

end BMSZ.Theory.Paper.JAMS.RankTwo
