import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayPairIndex
import CombUnipotent.Annihilator.SeriesRayCorrection
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The whole block correction tends to one in a separated order. -/
theorem ray_rest
    (s : Fin n → Bool)
    (u : ℝ → Fin n → ℝ)
    (h : ∀ i j : Fin n, i < j → Tendsto (fun t ↦ u t i - u t j) atTop atTop) :
    Tendsto (fun t ↦ rayRest s (u t)) atTop (𝓝 1) := by
  have hp : ∀ p ∈ rayPairs n,
      Tendsto (fun t ↦ rayCorrection (s p.1) (s p.2) (u t p.1) (u t p.2)) atTop (𝓝 1) := by
    intro p hp
    exact ray_correction (s p.1) (s p.2) (fun t ↦ u t p.1) (fun t ↦ u t p.2)
      (h p.1 p.2 ((ray_pair_index p).mp hp))
  simpa [rayRest] using tendsto_finsetProd (rayPairs n) hp

end BMSZ.Counting.Continuation.AV.Packet
