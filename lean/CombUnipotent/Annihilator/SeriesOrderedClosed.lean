import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesOrderedLeft

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type}

/-- The simultaneous span is closed under multiplication. -/
theorem ordered_closed
    (X : ι → HCModule S)
    (b c : ∀ i, Module.End ℂ (X i).M.V)
    (hb : b ∈ orderedSpan X)
    (hc : c ∈ orderedSpan X) :
    b * c ∈ orderedSpan X := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨t, rfl⟩
      exact ordered_left X t c hc
  | zero =>
      simpa only [zero_mul] using (orderedSpan X).zero_mem
  | add x y hx hy ihx ihy =>
      rw [add_mul]
      exact (orderedSpan X).add_mem ihx ihy
  | smul a x hx ih =>
      rw [smul_mul_assoc]
      exact (orderedSpan X).smul_mem a ih

end BMSZ.Counting.Continuation.AV.Packet
