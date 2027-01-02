import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedOrbitAction

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Classical Topology Matrix Matrix.Norms.Elementwise
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {H J : Type} [Group H] [Group J]

/-- Only the trace coefficient is invariant along the covering kernel. -/
theorem levi_orbit_kernel (ρ : H →* (Matrix κ κ ℂ)) (D : Matrix κ κ ℂ) (h k : H) (hh : ρ h = 1) : ρ (h * k) * D * ρ (h * k)⁻¹ = ρ k * D * ρ k⁻¹ := by
  have hi : ρ h⁻¹ = 1 := by
    have hprod : ρ h * ρ h⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    rw [hh, one_mul] at hprod
    exact hprod
  rw [levi_orbit_action ρ D h k, hh, hi, one_mul, mul_one]

end BMSZ.Theory.LeviExtension
