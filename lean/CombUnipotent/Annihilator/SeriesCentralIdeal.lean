import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesCentralOver
import CombUnipotent.Annihilator.SeriesClosureRecovery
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

/-- The generalized character and upper variety force the coatom. -/
theorem central_ideal
    (hx : X.Simple)
    (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (hg : Generalized ψ X.M)
    (hv : D.pbw.variety X.M.ann ⊆ D.pbw.variety I) :
    X.M.ann = I := by
  exact packet_recovery hc hu hx (central_over hx hg) hv

end BMSZ.Counting.Continuation.AV.Packet
