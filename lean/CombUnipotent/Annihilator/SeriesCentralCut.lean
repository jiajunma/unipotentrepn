import CombUnipotent.Annihilator.PairSeries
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

/-- Inclusion over the ideal puts the label in the geometric cutoff. -/
theorem central_cut (M : RealLabels S Γ) (c : Central R₀) (lam : B.Weight) (μ : Q₀.Q)
    (hI : Over (c.χ (lam + μ.val)) I) (a : Γ)
    (ha : InBlock I Z χ (M.obj a)) :
    a ∈ irreducibles M c lam (D.pbw.variety I) μ := by
  exact ⟨generalized_of_over (packet_inherit hI ha.1), D.pbw.antitone ha.1⟩

end BMSZ.Counting.Continuation.AV.Packet
