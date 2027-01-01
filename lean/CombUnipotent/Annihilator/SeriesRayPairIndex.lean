import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- Membership of a strict pair. -/
theorem ray_pair_index (p : Fin n × Fin n) : p ∈ rayPairs n ↔ p.1 < p.2 := by
  simp [rayPairs]

end BMSZ.Counting.Continuation.AV.Packet
