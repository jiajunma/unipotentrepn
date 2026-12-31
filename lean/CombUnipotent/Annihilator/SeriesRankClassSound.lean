import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Equivalent pairs have equal classes. -/
theorem count_class_sound (hx : Member I Z χ X) (hy : Member I Z χ Y)
    (e : X.Equivalent Y) : toClass I Z χ X hx = toClass I Z χ Y hy := by
  exact Quot.sound e

end BMSZ.Counting.Continuation.AV.Packet
