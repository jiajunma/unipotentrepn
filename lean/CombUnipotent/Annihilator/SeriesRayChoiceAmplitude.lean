import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayChoiceMem
import CombUnipotent.Annihilator.SeriesRayWeighted
import CombUnipotent.Annihilator.SeriesRayChoices

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000

/-- The entire amplitude tends to the inducing sign times the common scalar. -/
theorem ray_choice_amplitude (m l : Fin n → ℕ) (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ) (b : ι → ℝ) (c : ℂ) (p : rayChoice ι)
    (hp : p ∈ rayChoices m l e A b) (s : ι → Bool) :
    Tendsto (rayAmplitude m l e A b c p s) atTop (𝓝 (rayScalar m l e c p s)) := by
  have ho := (ray_choice_mem m l e A b p).mp hp
  exact ray_weighted (raySize m l) (rayPlace m l e p) p.2 s (rayAxis A) b ho c (rayAxes m l e p)

end BMSZ.Counting.Continuation.AV.Packet
