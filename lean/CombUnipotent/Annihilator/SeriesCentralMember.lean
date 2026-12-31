import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesCentralCharacter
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

/-- Simple pairs can be selected by character, support and sector alone. -/
theorem central_member (hx : X.Simple)
    (hc : IsCoatom I)
    (hz : Over ψ I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I) :
    Member I Z χ X ↔ Generalized ψ X.M ∧ (D.pbw.variety X.M.ann ⊆ D.pbw.variety I) ∧ (∀ z : Z, ∀ v, X.action z.val v = χ z • v) := by
  constructor
  · intro h
    rcases h with ⟨hX, hann, hact⟩
    rcases (central_character hx hc hz hu).mp hann with ⟨hg, hv⟩
    exact ⟨hg, hv, hact⟩
  · rintro ⟨hg, hv, hact⟩
    exact ⟨hx, (central_character hx hc hz hu).mpr ⟨hg, hv⟩, hact⟩

end BMSZ.Counting.Continuation.AV.Packet
