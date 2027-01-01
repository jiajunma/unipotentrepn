import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayRewrite
import CombUnipotent.Annihilator.SeriesRayChoices

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000

/-- An exact exponential and amplitude identity before taking the limit. -/
theorem ray_choice_term (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ) (b : ι → ℝ) (c : ℂ)
    (p : rayChoice ι) (s : ι → Bool) (t : ℝ) :
    rayScalar m l e c p s *
        ((rayFactors (raySize m l) (rayPlace m l e p) p.2 s
          (axisPath (rayAxis A) b t) : ℝ) : ℂ) =
      rayAmplitude m l e A b c p s t *
        ((Real.exp (axisLog (rayAxis A) b (rayVector m l e p) t) : ℝ) : ℂ) := by
  simpa only [rayScalar, rayAmplitude, rayVector] using
    (ray_rewrite (raySize m l) (rayPlace m l e p) p.2 s (rayAxis A) b c
      (rayAxes m l e p) t)

end BMSZ.Counting.Continuation.AV.Packet
