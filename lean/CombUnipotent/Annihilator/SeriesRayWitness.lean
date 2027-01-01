import CombUnipotent.Annihilator.SeriesRayData

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- Different exponent vectors differ on at least one axis. -/
theorem ray_witness (a x : ι → ℝ) (hne : x ≠ a) : ∃ i, x i ≠ a i := by
  classical
  by_contra h
  apply hne
  funext i
  by_contra hi
  exact h ⟨i, hi⟩

end BMSZ.Counting.Continuation.AV.Packet
