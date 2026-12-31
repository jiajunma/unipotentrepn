import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Foundations
import CombUnipotent.Annihilator.StrictVariety
import CombUnipotent.Annihilator.SeriesClosureInherit
import CombUnipotent.Annihilator.SeriesClosureMember

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory BMSZ.Theory.TypeAPacket
variable {ψ : Character D.U} {J : TwoSidedIdeal D.U}

/-- The packet condition on a simple pair can be tested by the two characters and the variety. -/
theorem packet_test (hc : IsCoatom I)
    (hz : Over ψ I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (hx : X.Simple) :
    Member I Z χ X ↔ Over ψ X.M.ann ∧ (∀ z : Z, ∀ v, X.action z.val v = χ z • v) ∧ D.pbw.variety X.M.ann ⊆ D.pbw.variety I := by
  constructor
  · intro h
    rcases h with ⟨hx', hI, hs⟩
    exact ⟨packet_inherit hz hI, hs, D.pbw.antitone hI⟩
  · rintro ⟨ho, hs, hv⟩
    exact packet_member hc hu hx ho hs hv

end BMSZ.Counting.Continuation.AV.Packet
