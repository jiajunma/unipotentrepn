import CombUnipotent.Annihilator.SeriesWindowTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}

/-- Simplicity for the full joint action. -/
theorem window_joint (X : ι → HCModule S) (hs : ∀ i, (X i).Simple) : ∀ i, (X i).joint.Simple := by
  intro i
  exact (X i).joint_simple.mpr (hs i)

end BMSZ.Counting.Continuation.AV.Packet
