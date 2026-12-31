import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- A nonempty composition series supplies the actual first short exact sequence. -/
theorem series_head (t : Series X (Y :: l)) :
    Y.Simple ∧ ∃ U : HCModule S, Short U X Y ∧ Series U l := by
  cases t with
  | cons e s t => exact ⟨s, _, e, t⟩

end BMSZ.Counting.Continuation.AV.Packet
