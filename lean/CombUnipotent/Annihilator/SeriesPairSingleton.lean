import CombUnipotent.Annihilator.SeriesPairBottom
import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairHead
import CombUnipotent.Annihilator.SeriesPairOneStep

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- A one-term series identifies the pair with its given simple factor. -/
theorem series_singleton (t : Series X [Y]) :
    X.Equivalent Y := by
  obtain ⟨_, U, h, tU⟩ := series_head t
  exact series_one_step h (series_bottom tU)

end BMSZ.Counting.Continuation.AV.Packet
