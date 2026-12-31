import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerExact
import CombUnipotent.Annihilator.SeriesLayerSector
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.Foundations

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}
open BMSZ.Theory.TypeAPacket
variable {Γ : Type} {T : Γ → HCModule S} {k : List Γ} {j : Γ}
    {W W' : Submodule ℂ X.M.V} {ψ : Character D.U}

/-- The sector and the ambient support put the simultaneous factors in the packet. -/
theorem layer_packet (p : PairSeries X T W k)
    (hx : ∀ a ∈ k, (T a).Simple)
    (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (ho : Over ψ X.M.ann)
    (hs : ∀ z : Z, ∀ v, X.action z.val v = χ z • v)
    (hv : D.pbw.variety X.M.ann ⊆ D.pbw.variety I) :
    ∀ a ∈ k, Member I Z χ (T a) := by
  intro a ha
  exact ⟨hx a ha, le_of_eq (layer_exact p hx hc hu ho hv ha).symm, layer_sector p hs a ha⟩

end BMSZ.Counting.Continuation.AV.Packet
