import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesMassCons

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The total multiplicity bounds the head coefficient. -/
theorem mass_head (R : HCModule S → Ω → ℕ) (Y : HCModule S) (l : List (HCModule S)) (x : Ω) :
    R Y x ≤ ((Y :: l).map (fun Y => R Y x)).sum := by
  rw [mass_cons (Y := Y) (l := l) R x]
  exact Nat.le_add_right _ _

end BMSZ.Counting.Continuation.AV.Packet
