import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesClosureEquality
import CombUnipotent.Annihilator.SeriesClosureDimension

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

/-- Recover the greatest ideal directly from the closed support bound. -/
theorem packet_recovery (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (hx : X.Simple)
    (ho : Over ψ X.M.ann)
    (hv : D.pbw.variety X.M.ann ⊆ D.pbw.variety I) :
    X.M.ann = I := by exact packet_equality hc hu hx ho (packet_dimension hv)

end BMSZ.Counting.Continuation.AV.Packet
