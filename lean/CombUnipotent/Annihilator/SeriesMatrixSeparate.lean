import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixDisjoint
import CombUnipotent.Annihilator.SeriesMatrixLabels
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

/-- The induction parameters classify the resulting pairs without repetition. -/
theorem matrix_separate [Finite L]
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
    (hp : ∀ V : HCModule S, Member I Z χ V → ∃ x, 0 < R V x)
    (hl : ∀ i, PairSeries (f i) M.obj ⊤ (ks i)) :
    ∀ i j, HCModule.Equivalent (f i) (f j) → i = j := by
  exact matrix_disjoint M f ks hi hl
    (matrix_labels M ks hk hi h f R hv ho hu hs hp)

end BMSZ.Counting.Continuation.AV.Packet
