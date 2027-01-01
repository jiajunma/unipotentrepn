import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The following positions form a strict upper interval. -/
theorem ray_following (i : Fin n) : (Finset.univ.filter fun j : Fin n ↦ i < j) = Finset.Ioi i := by
  ext j
  simp [Finset.mem_filter, Finset.mem_Ioi]

end BMSZ.Counting.Continuation.AV.Packet
