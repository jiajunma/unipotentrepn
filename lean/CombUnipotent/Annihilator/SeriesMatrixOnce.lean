import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixSimple
import CombUnipotent.Annihilator.SeriesMatrixSeparate
import CombUnipotent.Annihilator.SeriesRankOnce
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

/-- Every member of the sector occurs at exactly one parameter. -/
theorem matrix_once [Finite L]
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
    (hl : ∀ i, PairSeries (f i) M.obj ⊤ (ks i))
    (X : HCModule S) (hx : Member I Z χ X) :
    ∃! i, (f i).Equivalent X := by
  exact count_once f (matrix_simple M ks hk hi h f R hv ho hu hs hp hl)
    (matrix_separate M ks hk hi h f R hv ho hu hs hp hl) h X hx

end BMSZ.Counting.Continuation.AV.Packet
