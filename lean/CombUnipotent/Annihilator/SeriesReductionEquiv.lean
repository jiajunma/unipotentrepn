import CombUnipotent.Annihilator.SeriesReductionData
import CombUnipotent.Annihilator.Scalar
import CombUnipotent.Annihilator.WallFibreFinite
import CombUnipotent.Annihilator.PacketBound
import CombUnipotent.Annihilator.SeriesReductionSector
import CombUnipotent.Annihilator.SeriesReductionValues
import CombUnipotent.Annihilator.SeriesReductionShared
import CombUnipotent.Annihilator.SeriesReductionFiltration
import CombUnipotent.Annihilator.SeriesMatrixEquiv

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

/-- The induction bijection from the geometric packet and the intrinsic matrix. -/
theorem reduction_equiv [Finite L]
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
    (h : ListBound I Z χ (Nat.card L)) :
    ∃ hm : ∀ i, Member I Z χ (f i), ∃ e : L ≃ Classes I Z χ, ∀ i, e i = toClass I Z χ (f i) (hm i) := by
  apply matrix_equiv M (fun i ↦ reductionList M hf (f i))
    (reduction_sector M hf f hc hu hg hz hv) hi h f R
    (reduction_values M hf f R hR) ho ha (reduction_shared M hf f R hs) hp
    (fun i ↦ reduction_filtration M hf (f i))

end BMSZ.Counting.Continuation.AV.Packet
