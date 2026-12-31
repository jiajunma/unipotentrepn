import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerContained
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

/-- Simple constituents of a simultaneous filtration inherit block membership. -/
theorem layer_members (p : PairSeries X T W k)
    (hx : ∀ a ∈ k, (T a).Simple)
    (hb : InBlock I Z χ X) :
    ∀ a ∈ k, Member I Z χ (T a) := by
  intro a ha
  exact ⟨hx a ha, layer_contained p hb ha⟩

end BMSZ.Counting.Continuation.AV.Packet
