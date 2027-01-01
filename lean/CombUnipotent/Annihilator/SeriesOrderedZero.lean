import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesOrderedScale

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type} [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

/-- The trace of the zero tuple vanishes. -/
theorem ordered_zero
    (X : ι → HCModule S)
    (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i)
    (i : ι) :
    tupleTrace X u p i 0 = 0 := by
  simpa using ordered_scale X u p i 0 0

end BMSZ.Counting.Continuation.AV.Packet
