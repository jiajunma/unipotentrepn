import CombUnipotent.Annihilator.SeriesReductionData
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.WallFibreFinite
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.SeriesReductionSimple
import CombUnipotent.Annihilator.SeriesReductionSeparate
import CombUnipotent.Annihilator.SeriesRankOnce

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

/-- Every simple pair in the packet is an induction for a unique parameter. -/
theorem reduction_once [Finite L]
    (M : RealLabels S Γ)
    (hf : FiniteReal M)
    (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hR : ∀ i (k : List Γ), PairSeries (f i) M.obj ⊤ k → ∀ x, ((k.map M.obj).map (fun Y => R Y x)).sum = R (f i) x)
    (hc : IsCoatom I)
    (hu : ∀ J : TwoSidedIdeal D.U, IsCoatom J → Over ψ J → J = I)
    (hg : ∀ i, Generalized ψ (f i).M)
    (hz : ∀ i, ∀ z : Z, ∀ v, (f i).action z.val v = χ z • v)
    (hv : ∀ i, D.pbw.variety (f i).M.ann ⊆ D.pbw.variety I)
    (hi : LinearIndependent ℂ (fun i ↦ reductionColumn M hf (f i)))
    (ho : ∀ i, ∃ x, 0 < R (f i) x)
    (ha : ∀ i x, R (f i) x ≤ 1)
    (hs : ∀ i j a, reductionOccurs M (f i) a → reductionOccurs M (f j) a → ∀ x, 0 < R (f i) x ↔ 0 < R (f j) x)
    (hp : ∀ V : HCModule S, Member I Z χ V → ∃ x, 0 < R V x)
    (h : ListBound I Z χ (Nat.card L))
    (X : HCModule S) (hx : Member I Z χ X) :
    ∃! i, (f i).Equivalent X := by
  exact count_once f (reduction_simple M hf f R hR hc hu hg hz hv hi ho ha hs hp h) (reduction_separate M hf f R hR hc hu hg hz hv hi ho ha hs hp h) h X hx

end BMSZ.Counting.Continuation.AV.Packet
