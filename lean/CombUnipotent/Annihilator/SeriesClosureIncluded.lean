import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesClosureLargest
import CombUnipotent.Annihilator.SeriesClosureProper

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

/-- The simple annihilator lies in the greatest ideal. -/
theorem packet_included
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (hx : X.Simple)
    (ho : Over ψ X.M.ann) :
    X.M.ann ≤ I := by exact packet_largest hu (packet_proper hx ho) ho

end BMSZ.Counting.Continuation.AV.Packet
