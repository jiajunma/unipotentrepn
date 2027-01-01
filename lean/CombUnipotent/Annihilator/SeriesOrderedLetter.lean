import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesOrderedLie
import CombUnipotent.Annihilator.SeriesOrderedCompact
import CombUnipotent.Annihilator.SeriesOrderedGenerator

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type}

/-- The two kinds of letters are in the span. -/
theorem ordered_letter (X : ι → HCModule S) (z : D.U ⊕ S.K.G) :
    jointTuple X (FreeAlgebra.ι ℂ z) ∈ orderedSpan X := by
  cases z with
  | inl a =>
      rw [ordered_lie]
      exact ordered_generator X (a, 1)
  | inr k =>
      rw [ordered_compact]
      exact ordered_generator X (1, k)

end BMSZ.Counting.Continuation.AV.Packet
