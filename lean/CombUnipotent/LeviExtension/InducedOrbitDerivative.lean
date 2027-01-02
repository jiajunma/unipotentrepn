import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedOrbitProduct

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Classical Topology Matrix Matrix.Norms.Elementwise
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {H J : Type} [Group H] [Group J]

/-- One ambient derivative supplies all conjugated derivatives. -/
theorem levi_orbit_derivative (ρ : H →* (Matrix κ κ ℂ)) (k : H) (g : ℝ → H) (A : Matrix κ κ ℂ) (hA : ∀ i j : κ, HasDerivAt (fun t : ℝ => ρ (g t) i j) (A i j) 0) : ∀ i j : κ, HasDerivAt (fun t : ℝ => ρ (k⁻¹ * g t * k) i j) ((ρ k⁻¹ * A * ρ k) i j) 0 := by
  intro i j
  simpa only [map_mul] using
    levi_orbit_product (ρ k⁻¹) (ρ k) (fun t => ρ (g t)) A hA i j

end BMSZ.Theory.LeviExtension
