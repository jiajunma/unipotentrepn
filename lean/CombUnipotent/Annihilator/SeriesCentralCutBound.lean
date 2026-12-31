import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesCentralInclusion
import CombUnipotent.Annihilator.SeriesBoundByLabels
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

/-- The geometric fibre gives a list bound for each sector. -/
theorem central_cut_bound (M : RealLabels S Γ) (c : Central R₀) (lam : B.Weight) (μ : Q₀.Q)
    (hI : Over (c.χ (lam + μ.val)) I)
    (hf : FiniteReal M)
    (hb : Nat.card (irreducibles M c lam (D.pbw.variety I) μ) ≤ n) :
    ListBound I Z χ n := by
  apply (bound_by_labels M n).mpr
  letI : Finite ↥(irreducibles M c lam (D.pbw.variety I) μ) :=
    ((hf.2.2 (c.χ (lam + μ.val))).subset
      (show irreducibles M c lam (D.pbw.variety I) μ ⊆
        {i | Generalized (c.χ (lam + μ.val)) (M.obj i).M} from fun i hi => hi.1)).to_subtype
  obtain ⟨e⟩ := central_inclusion (Z := Z) (χ := χ) M c lam μ hI
  refine ⟨Finite.of_injective e e.injective, ?_⟩
  exact (Nat.card_le_card_of_injective e e.injective).trans hb

end BMSZ.Counting.Continuation.AV.Packet
