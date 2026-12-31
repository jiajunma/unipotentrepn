import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerIdeal
import CombUnipotent.Annihilator.SeriesLayerRestriction
import CombUnipotent.Annihilator.SeriesClosureInherit
import CombUnipotent.Annihilator.SeriesClosureRecovery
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

/-- The PBW bound determines the full annihilator of each occurrence. -/
theorem layer_exact (p : PairSeries X T W k)
    (hx : ∀ a ∈ k, (T a).Simple)
    (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (ho : Over ψ X.M.ann)
    (hv : D.pbw.variety X.M.ann ⊆ D.pbw.variety I)
    (hj : j ∈ k) :
    (T j).M.ann = I := by
  exact packet_recovery hc hu (hx j hj) (packet_inherit ho (layer_ideal p hj))
    (Set.Subset.trans (layer_restriction p hj) hv)

end BMSZ.Counting.Continuation.AV.Packet
