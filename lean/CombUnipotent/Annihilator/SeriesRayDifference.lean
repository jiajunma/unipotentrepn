import CombUnipotent.Annihilator.SeriesRayData

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- The path is linear in its two coefficient vectors. -/
theorem ray_difference (a b : ι → ℝ) (i j : ι) (t : ℝ) :
    axisPath a b t i - axisPath a b t j =
      2 * (t ^ 2 * (a i - a j) + t * (b i - b j)) := by
  simp only [axisPath]
  ring

end BMSZ.Counting.Continuation.AV.Packet
