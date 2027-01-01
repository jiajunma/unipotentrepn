import CombUnipotent.Annihilator.SeriesOrderedTests
import CombUnipotent.Annihilator.SeriesOrderedScalar
import CombUnipotent.Annihilator.SeriesOrderedIdentity
import CombUnipotent.Annihilator.SeriesOrderedLetter
import CombUnipotent.Annihilator.SeriesOrderedAdd
import CombUnipotent.Annihilator.SeriesOrderedMul
import CombUnipotent.Annihilator.SeriesOrderedClosed

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type}

/-- Every word in the simultaneous action lies in the ordered span. -/
theorem ordered_span (X : ι → HCModule S)
    (a : S.PairAlgebra) :
    jointTuple X a ∈ orderedSpan X := by
  induction a using FreeAlgebra.induction with
  | grade0 c =>
      rw [ordered_scalar]
      exact (orderedSpan X).smul_mem c (ordered_identity X)
  | grade1 z =>
      exact ordered_letter X z
  | add a b ha hb =>
      rw [ordered_add]
      exact (orderedSpan X).add_mem ha hb
  | mul a b ha hb =>
      rw [ordered_mul]
      exact ordered_closed X _ _ ha hb

end BMSZ.Counting.Continuation.AV.Packet
