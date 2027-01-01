import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayStrictPosition
import CombUnipotent.Annihilator.SeriesRaySignedGap
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- A maximal placement separates every pair in every ordered block. -/
theorem ray_order
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (a b : ι → ℝ)
    (hx : rayExponent k e δ = a) :
    rayOrder k e δ a b := by
  intro z i j h
  exact ray_signed_gap δ a b (rayIndex k e z i) (rayIndex k e z j)
    (ray_strict_position k e δ a hx z i j h)

end BMSZ.Counting.Continuation.AV.Packet
