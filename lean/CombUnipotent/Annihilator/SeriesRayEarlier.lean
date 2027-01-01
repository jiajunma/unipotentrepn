import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The preceding positions form a strict lower interval. -/
theorem ray_earlier (i : Fin n) : (Finset.univ.filter fun j : Fin n ↦ j < i) = Finset.Iio i := by
  ext j
  simp

end BMSZ.Counting.Continuation.AV.Packet
