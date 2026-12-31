import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The empty series has coefficient zero. -/
theorem mass_empty (R : HCModule S → Ω → ℕ) (x : Ω) :
    ((([] : List (HCModule S))).map (fun Y => R Y x)).sum = 0 := by rw [List.map_nil, List.sum_nil]

end BMSZ.Counting.Continuation.AV.Packet
