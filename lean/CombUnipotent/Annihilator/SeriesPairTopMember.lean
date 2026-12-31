import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairConstituents

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The first quotient of a finite series is a packet member. -/
theorem series_top_member (t : Series X (Y :: l)) (hb : InBlock I Z χ X) : Member I Z χ Y := by
  exact series_constituents t hb Y (by simp)

end BMSZ.Counting.Continuation.AV.Packet
