import CombUnipotent.LeviExtension.InducedTraceFormula
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The real difference quotient of the projected matrix curve at zero. -/
def factorDifference (F : ℝ → Matrix κ κ ℂ) (t : ℝ) : Matrix κ κ ℂ :=
  t⁻¹ • (F t - F 0)

end BMSZ.Theory.LeviExtension
