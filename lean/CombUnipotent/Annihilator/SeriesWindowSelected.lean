import CombUnipotent.Annihilator.SeriesWindowTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, IsSimpleModule R (V i)]

/-- Read the chosen coordinate of the projection. -/
theorem window_selected (j : ι) (v : V j) :
    ((Pi.single j v : ∀ i, V i) j) = v := by
  classical
  rw [Pi.single_eq_same]

end BMSZ.Counting.Continuation.AV.Packet
