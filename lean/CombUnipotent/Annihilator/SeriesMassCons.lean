import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- A single occurrence contributes its rank to the sum over a series. -/
theorem mass_cons (R : HCModule S → Ω → ℕ) (x : Ω) :
    ((Y :: l).map (fun Y => R Y x)).sum = R Y x + ((l).map (fun Y => R Y x)).sum := by
  rw [List.map_cons, List.sum_cons]

end BMSZ.Counting.Continuation.AV.Packet
