import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixPermutation
import CombUnipotent.Annihilator.SeriesMatrixWitness
import CombUnipotent.Annihilator.SeriesBoundByLabels
import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks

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

/-- The matrix criterion applies to the simple labels of the fixed sector. -/
theorem matrix_labels [Finite L]
    (M : RealLabels S Γ)
    (ks : L → List Γ)
    (hk : ∀ i a, a ∈ ks i → InBlock I Z χ (M.obj a))
    (hi : LinearIndependent ℂ (fun i ↦ classOf (ks i)))
    (h : ListBound I Z χ (Nat.card L))
    (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ R (M.obj a) x)).sum = R (f i) x)
    (ho : ∀ i, ∃ x, 0 < R (f i) x)
    (hu : ∀ i x, R (f i) x ≤ 1)
    (hs : ∀ i j a, a ∈ ks i → a ∈ ks j → ∀ x, 0 < R (f i) x ↔ 0 < R (f j) x)
    (hp : ∀ V : HCModule S, Member I Z χ V → ∃ x, 0 < R V x) :
    ∀ i, ∃ a, ks i = [a] := by
  obtain ⟨hfin, hcard⟩ :=
    (bound_by_labels (I := I) (Z := Z) (χ := χ) M (Nat.card L)).mp h
  letI := hfin
  exact matrix_permutation ks {a : Γ | InBlock I Z χ (M.obj a)} hk hi hcard
    (fun i ↦ R (f i)) (fun a ↦ R (M.obj a)) hv ho hu hs
    (matrix_witness (I := I) (Z := Z) (χ := χ) M ks hk R hp)

end BMSZ.Counting.Continuation.AV.Packet
