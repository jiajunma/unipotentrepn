import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesMassCons

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The total multiplicity bounds the first two occurrences. -/
theorem mass_two (R : HCModule S → Ω → ℕ) (x : Ω) :
    R Y x + R V x ≤ ((Y :: V :: l).map (fun Y => R Y x)).sum := by
  rw [mass_cons (Y := Y) (l := V :: l) R x, mass_cons (Y := V) (l := l) R x]
  omega

end BMSZ.Counting.Continuation.AV.Packet
