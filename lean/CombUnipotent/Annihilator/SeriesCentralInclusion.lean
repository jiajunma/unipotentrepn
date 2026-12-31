import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesCentralCut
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

/-- The sector labels embed in the geometric cutoff. -/
theorem central_inclusion (M : RealLabels S Γ) (c : Central R₀) (lam : B.Weight)
    (μ : Q₀.Q) (hI : Over (c.χ (lam + μ.val)) I) :
    Nonempty ({a : Γ // InBlock I Z χ (M.obj a)} ↪
      ↥(irreducibles M c lam (D.pbw.variety I) μ)) := by
  refine ⟨⟨fun a => ⟨a.val, central_cut M c lam μ hI a.val a.property⟩, ?_⟩⟩
  intro a b h
  apply Subtype.ext
  exact congrArg (fun u : ↥(irreducibles M c lam (D.pbw.variety I) μ) => u.val) h

end BMSZ.Counting.Continuation.AV.Packet
