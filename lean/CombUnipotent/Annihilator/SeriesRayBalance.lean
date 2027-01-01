import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayCardinal
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The excess of later positions over earlier positions. -/
theorem ray_balance (i : Fin n) : ((Finset.Ioi i).card : ℝ) - ((Finset.Iio i).card : ℝ) = ((n : ℝ) - 1 - 2 * (i.val : ℝ)) := by
  rw [ray_cardinal i, Fin.card_Iio i]
  ring

end BMSZ.Counting.Continuation.AV.Packet
