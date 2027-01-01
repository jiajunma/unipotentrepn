import CombUnipotent.Annihilator.SeriesOrderedTests

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type}

/-- All ordered products belong to the span. -/
theorem ordered_generator (X : ι → HCModule S) (t : D.U × S.K.G) :
    orderedTuple X t ∈ orderedSpan X := by
  exact Submodule.subset_span ⟨t, rfl⟩

end BMSZ.Counting.Continuation.AV.Packet
