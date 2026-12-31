import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerIdeal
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

/-- The simultaneous layers remain in the prescribed block. -/
theorem layer_contained (p : PairSeries X T W k) (hb : InBlock I Z χ X) (hj : j ∈ k) : InBlock I Z χ (T j) := by
  exact ⟨hb.1.trans (layer_ideal p hj), layer_sector p hb.2 j hj⟩

end BMSZ.Counting.Continuation.AV.Packet
