import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairSingleton
import CombUnipotent.Annihilator.SeriesPairMember
import CombUnipotent.Annihilator.SeriesPairTopMember

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The last step with its block condition yields a simple object. -/
theorem series_terminal (t : Series X [Y]) (hb : InBlock I Z χ X) : Member I Z χ X := by
  exact series_member (I := I) (Z := Z) (χ := χ)
    (series_singleton t)
    (series_top_member (I := I) (Z := Z) (χ := χ) t hb)

end BMSZ.Counting.Continuation.AV.Packet
