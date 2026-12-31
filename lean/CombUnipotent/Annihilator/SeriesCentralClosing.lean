import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesCentralIdeal
import CombUnipotent.Annihilator.SeriesCentralEntry
import CombUnipotent.Annihilator.SeriesLayerRestriction
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.WallFibreFinite
import CombUnipotent.Annihilator.PacketBound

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
open RealProducts
variable {B : Flag D} {R₀ : B.Roots} {Q₀ : R₀.Lattice} {n : ℕ}

/-- The full annihilator of a simultaneous factor is determined without scalar action of the centre on the ambient pair. -/
theorem central_closing (p : PairSeries X T W k)
    (hx : ∀ a ∈ k, (T a).Simple)
    (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (hg : Generalized ψ X.M)
    (hv : D.pbw.variety X.M.ann ⊆ D.pbw.variety I)
    (hj : j ∈ k) :
    (T j).M.ann = I := by
  exact central_ideal (hx j hj) hc hu (central_entry p hg j hj)
    (Set.Subset.trans (layer_restriction p hj) hv)

end BMSZ.Counting.Continuation.AV.Packet
