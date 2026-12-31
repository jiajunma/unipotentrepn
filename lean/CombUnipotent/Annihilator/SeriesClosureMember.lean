import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesClosureRecovery

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

/-- The simple pair is a packet member under the geometric bound and central conditions. -/
theorem packet_member
    (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (hx : X.Simple)
    (ho : Over ψ X.M.ann)
    (hs : ∀ z : Z, ∀ v, X.action z.val v = χ z • v)
    (hv : D.pbw.variety X.M.ann ⊆ D.pbw.variety I) :
    Member I Z χ X := by
  exact ⟨hx, (packet_recovery hc hu hx ho hv).symm.le, hs⟩

end BMSZ.Counting.Continuation.AV.Packet
