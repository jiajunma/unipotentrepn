import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- An empty series is carried by the zero module. -/
theorem series_bottom (t : Series X []) : Subsingleton X.M.V := by
  cases t with
  | nil _ h => exact h

end BMSZ.Counting.Continuation.AV.Packet
