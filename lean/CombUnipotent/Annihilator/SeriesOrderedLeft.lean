import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesOrderedProduct
import CombUnipotent.Annihilator.SeriesOrderedGenerator

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type}

/-- Left multiplication by a fixed ordered word preserves the span. -/
theorem ordered_left (X : ι → HCModule S) (t : D.U × S.K.G)
    (b : ∀ i, Module.End ℂ (X i).M.V) (hb : b ∈ orderedSpan X) :
    orderedTuple X t * b ∈ orderedSpan X := by
  unfold orderedSpan at hb
  induction hb using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨s, rfl⟩
      rcases t with ⟨a, k⟩
      rcases s with ⟨b, l⟩
      rw [ordered_product]
      exact ordered_generator X _
  | zero =>
      rw [mul_zero]
      exact (orderedSpan X).zero_mem
  | add x y hx hy ihx ihy =>
      rw [mul_add]
      exact (orderedSpan X).add_mem ihx ihy
  | smul c x hx ihx =>
      rw [mul_smul_comm]
      exact (orderedSpan X).smul_mem c ihx

end BMSZ.Counting.Continuation.AV.Packet
