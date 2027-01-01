import CombUnipotent.Annihilator.SeriesRayData

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- The difference of two logarithmic summands. -/
theorem ray_term (a b x : ι → ℝ) (i : ι) (t : ℝ) :
    x i * axisPath a b t i / 2 - a i * axisPath a b t i / 2 =
      t ^ 2 * ((x i - a i) * a i) + t * ((x i - a i) * b i) := by
  unfold axisPath
  ring

end BMSZ.Counting.Continuation.AV.Packet
