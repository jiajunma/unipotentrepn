import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.Theory.InducedUnitaryHaar

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Classical Topology Matrix Matrix.Norms.Elementwise
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {H J : Type} [Group H] [Group J]

/-- The compact dependence can be moved to the trace matrix. -/
theorem levi_orbit_trace (L A R D : Matrix κ κ ℂ) :
    Matrix.trace (L * A * R * D) = Matrix.trace (A * (R * D * L)) := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm L (A * (R * D))]
  simp only [Matrix.mul_assoc]

end BMSZ.Theory.LeviExtension
