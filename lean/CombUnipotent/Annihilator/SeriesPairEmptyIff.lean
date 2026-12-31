import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairBottom

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- An empty factor list exists exactly for zero pairs. -/
theorem series_empty_iff (X : HCModule S) : Series X [] ↔ Subsingleton X.M.V := by
  constructor
  · exact series_bottom
  · exact fun h => Series.nil X h

end BMSZ.Counting.Continuation.AV.Packet
