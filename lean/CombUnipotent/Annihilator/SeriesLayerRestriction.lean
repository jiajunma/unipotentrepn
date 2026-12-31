import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerIdeal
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

/-- The variety of each layer lies in the ambient variety. -/
theorem layer_restriction (p : PairSeries X T W k) (hj : j ∈ k) :
    D.pbw.variety (T j).M.ann ⊆ D.pbw.variety X.M.ann := by
  exact D.pbw.antitone (layer_ideal p hj)

end BMSZ.Counting.Continuation.AV.Packet
