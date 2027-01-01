import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayWitness

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- The sum of squared differences is positive. -/
theorem ray_distance (a x : ι → ℝ) (hne : x ≠ a) :
    0 < (∑ i, (x i - a i) ^ 2) := by
  refine Finset.sum_pos' (fun i _ => sq_nonneg (x i - a i)) ?_
  obtain ⟨i, hi⟩ := ray_witness a x hne
  exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

end BMSZ.Counting.Continuation.AV.Packet
