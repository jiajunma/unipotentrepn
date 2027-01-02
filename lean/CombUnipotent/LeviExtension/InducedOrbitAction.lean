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

/-- The conjugated coefficient transforms under the full group. -/
theorem levi_orbit_action (ρ : H →* (Matrix κ κ ℂ)) (D : Matrix κ κ ℂ) (h k : H) : ρ (h * k) * D * ρ (h * k)⁻¹ = ρ h * (ρ k * D * ρ k⁻¹) * ρ h⁻¹ := by
  rw [mul_inv_rev h k]
  simp only [map_mul, Matrix.mul_assoc]

end BMSZ.Theory.LeviExtension
