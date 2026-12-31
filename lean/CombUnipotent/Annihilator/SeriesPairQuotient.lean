import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairImage
import CombUnipotent.Annihilator.SeriesPairQuotsector

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Both conditions descend to a quotient of pairs. -/
theorem series_quotient (f : X.M.V →ₗ[ℂ] Y.M.V) (hf : Respects X Y f)
    (hs : Function.Surjective f) (hb : InBlock I Z χ X) : InBlock I Z χ Y := by
  exact ⟨series_image f hf hs hb.1, series_quotsector f hf hs hb.2⟩

end BMSZ.Counting.Continuation.AV.Packet
