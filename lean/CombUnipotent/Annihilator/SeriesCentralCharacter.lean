import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesCentralIdeal
import CombUnipotent.Annihilator.SeriesClosureInherit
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

/-- The character and support criterion for a simple pair is sharp. -/
theorem central_character (hx : X.Simple)
    (hc : IsCoatom I)
    (hz : Over ψ I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I) :
    I ≤ X.M.ann ↔ Generalized ψ X.M ∧ D.pbw.variety X.M.ann ⊆ D.pbw.variety I := by
  constructor
  · intro h
    exact ⟨generalized_of_over (packet_inherit hz h), D.pbw.antitone h⟩
  · rintro ⟨hg, hv⟩
    exact le_of_eq (central_ideal hx hc hu hg hv).symm

end BMSZ.Counting.Continuation.AV.Packet
