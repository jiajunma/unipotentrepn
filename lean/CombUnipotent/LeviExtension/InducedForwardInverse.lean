import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedInverseDerivative

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology Matrix Matrix.Norms.Elementwise
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {H J : Type} [Group H] [Group J]

/-- The represented inverse path requires only the forward derivative. -/
theorem levi_forward_inverse (ρ : H →* (Matrix κ κ ℂ)) (p : ℝ → H) (U : Matrix κ κ ℂ) (hp : p 0 = 1) (hF : ∀ i j : κ, HasDerivAt (fun t : ℝ => ρ (p t) i j) (U i j) 0) : ∀ i j : κ, HasDerivAt (fun t : ℝ => ρ (p t)⁻¹ i j) ((-U) i j) 0 := by
  have hi : ∀ t, ρ (p t) * ρ (p t)⁻¹ = 1 := by
    intro t
    rw [← map_mul, mul_inv_cancel, map_one]
  exact factor_inverse_derivative (fun t => ρ (p t)) (fun t => ρ (p t)⁻¹) U
    (by rw [hp, map_one]) hF (Filter.Eventually.of_forall hi) (hi 0)

end BMSZ.Theory.LeviExtension
