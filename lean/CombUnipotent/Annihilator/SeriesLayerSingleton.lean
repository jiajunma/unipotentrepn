import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerShort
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

/-- The single simultaneous factor gives the required isomorphism. -/
theorem layer_singleton (p : PairSeries X T ⊤ [j]) : HCModule.Equivalent X (T j) := by
  exact layer_short p rfl rfl

end BMSZ.Counting.Continuation.AV.Packet
