import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesOrderedGenerator

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type}

/-- The identity belongs to the ordered span. -/
theorem ordered_identity (X : ι → HCModule S) :
    (1 : ∀ i, Module.End ℂ (X i).M.V) ∈ orderedSpan X := by
  have h : orderedTuple X (1, 1) = (1 : ∀ i, Module.End ℂ (X i).M.V) := by
    funext i
    change (X i).M.d 1 * (X i).action 1 = 1
    simp
  rw [← h]
  exact ordered_generator X (1, 1)

end BMSZ.Counting.Continuation.AV.Packet
