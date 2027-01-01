import CombUnipotent.Annihilator.SeriesRayPolynomial
import CombUnipotent.Annihilator.SeriesRayPolynomialGerm
import CombUnipotent.Annihilator.SeriesRayTestPolynomial
import CombUnipotent.Annihilator.SeriesRayTestGerm
import CombUnipotent.Annihilator.SeriesRayTraceValue

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ}

/-- Apply all differential tests before restricting to the quadratic path. -/
theorem ray_test_series
    (ls : List ℂ)
    (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ)
    (b : ι → ℝ)
    (c : ℂ)
    (s : ι → Bool)
    (hn : ∀ i, A i = rayHeight (raySize m l) (e i)) :
    ∀ᶠ t in atTop, rayTest ls (rayTrace m l e A b c s) (axisPath (rayAxis A) b t) = rayMultiplier ls A * raySeries m l e A b c s t := by
  refine (ray_polynomial_germ m l e A b c s).mono ?_
  intro t ht
  rw [ray_test_germ ls _ _ _ ht,
    ray_test_polynomial ls m l e A b c s hn (axisPath (rayAxis A) b t),
    ← ht.eq_of_nhds, ray_trace_value m l e A b c s t]

end BMSZ.Counting.Continuation.AV.Packet
