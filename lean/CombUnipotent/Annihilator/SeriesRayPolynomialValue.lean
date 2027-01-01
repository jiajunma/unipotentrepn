import CombUnipotent.Annihilator.SeriesRayPolynomial
import CombUnipotent.Annihilator.SeriesRayTermSplit
import CombUnipotent.Annihilator.SeriesRayTermSum

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ}

/-- Identify the finite polynomial as a sum of alternating expansions. -/
theorem ray_polynomial_value
    (m l : Fin n → ℕ) (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ) (b : ι → ℝ) (c : ℂ) (s : ι → Bool) (u : ι → ℝ) :
    rayPolynomial m l e A b c s u =
      ∑ p ∈ rayChoices m l e A b,
        rayScalar m l e c p s *
          ((rayModeSum (raySize m l) (rayPlace m l e p) p.2 s u : ℝ) : ℂ) := by
  rw [ray_term_split m l e A b c s u]
  exact Finset.sum_congr rfl fun p _ ↦ ray_term_sum m l e c s p u

end BMSZ.Counting.Continuation.AV.Packet
