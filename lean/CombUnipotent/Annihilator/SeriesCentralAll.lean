import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesCentralSector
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

/-- A uniform sector on the cutoff makes the membership tests agree. -/
theorem central_all (M : RealLabels S Γ) (c : Central R₀) (lam : B.Weight) (μ : Q₀.Q)
    (hc : IsCoatom I)
    (hI : Over (c.χ (lam + μ.val)) I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over (c.χ (lam + μ.val)) J → J = I)
    (hχ : ∀ a ∈ irreducibles M c lam (D.pbw.variety I) μ, ∀ z : Z, ∀ v, (M.obj a).action z.val v = χ z • v)
    (a : Γ) :
    InBlock I Z χ (M.obj a) ↔ a ∈ irreducibles M c lam (D.pbw.variety I) μ := by
  rw [central_sector M c lam μ hc hI hu a]
  exact ⟨fun h => h.1, fun h => ⟨h, hχ a h⟩⟩

end BMSZ.Counting.Continuation.AV.Packet
