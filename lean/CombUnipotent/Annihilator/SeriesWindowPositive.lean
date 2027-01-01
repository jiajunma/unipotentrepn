import CombUnipotent.Annihilator.SeriesWindowTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- Every nonzero finite window has nonzero complex dimension. -/
theorem window_positive (hn : ∀ i, Nontrivial (W i)) (i : ι) :
    (finrank ℂ (W i) : ℂ) ≠ 0 := by
  haveI := hn i
  have hpos : 0 < Module.finrank ℂ (W i) := Module.finrank_pos
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)

end BMSZ.Counting.Continuation.AV.Packet
