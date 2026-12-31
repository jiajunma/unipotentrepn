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

/-- The character and the cutoff detect ideal containment on every simple label. -/
theorem central_geometric (M : RealLabels S Γ) (c : Central R₀) (lam : B.Weight) (μ : Q₀.Q)
    (hc : IsCoatom I)
    (hI : Over (c.χ (lam + μ.val)) I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over (c.χ (lam + μ.val)) J → J = I)
    (a : Γ) :
    I ≤ (M.obj a).M.ann ↔ a ∈ irreducibles M c lam (D.pbw.variety I) μ := by
  change I ≤ (M.obj a).M.ann ↔
    Generalized (c.χ (lam + μ.val)) (M.obj a).M ∧
      D.pbw.variety (M.obj a).M.ann ⊆ D.pbw.variety I
  exact central_character (M.simple a) hc hI hu

end BMSZ.Counting.Continuation.AV.Packet
