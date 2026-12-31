import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesCentralClosing
import CombUnipotent.Annihilator.SeriesLayerSector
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

/-- All layers lie in the prescribed packet, even for a generalized character on the ambient pair. -/
theorem central_packet (p : PairSeries X T W k)
    (hx : ∀ a ∈ k, (T a).Simple)
    (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (hg : Generalized ψ X.M)
    (hv : D.pbw.variety X.M.ann ⊆ D.pbw.variety I)
    (hs : ∀ z : Z, ∀ v, X.action z.val v = χ z • v) :
    ∀ a ∈ k, Member I Z χ (T a) := by
  intro a ha
  have hann : (T a).M.ann = I := central_closing p hx hc hu hg hv ha
  refine ⟨hx a ha, ?_⟩
  refine ⟨?_, layer_sector p hs a ha⟩
  rw [hann]

end BMSZ.Counting.Continuation.AV.Packet
