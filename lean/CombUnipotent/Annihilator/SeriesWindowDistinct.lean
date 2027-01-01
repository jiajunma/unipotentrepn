import CombUnipotent.Annihilator.SeriesWindowTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}

/-- Recover equivalence of pairs from the joint action. -/
theorem window_distinct (X : ι → HCModule S) (hd : ∀ i j, (X i).Equivalent (X j) → i = j) : ∀ i j, AV.Equivalent (X i).joint (X j).joint → i = j := by
  intro i j h
  exact hd i j (((X i).joint_equivalent (X j)).mp h)

end BMSZ.Counting.Continuation.AV.Packet
