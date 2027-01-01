import CombUnipotent.Annihilator.SeriesRayData

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- Polarization of the two exponent vectors. -/
theorem ray_identity (a x : ι → ℝ) : (∑ i, (x i - a i) ^ 2) + 2 * (∑ i, (x i - a i) * a i) = (∑ i, (x i) ^ 2) - (∑ i, (a i) ^ 2) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end BMSZ.Counting.Continuation.AV.Packet
