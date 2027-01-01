import CombUnipotent.Annihilator.SeriesRayPolynomial

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ}

/-- Restriction of the independent variables to the quadratic path. -/
theorem ray_trace_value
    (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ)
    (b : ι → ℝ)
    (c : ℂ)
    (s : ι → Bool)
    (t : ℝ) :
    rayTrace m l e A b c s (axisPath (rayAxis A) b t) =
      raySeries m l e A b c s t := by
  rfl

end BMSZ.Counting.Continuation.AV.Packet
