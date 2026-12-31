import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.SeriesColumnSimple
import CombUnipotent.Annihilator.SeriesColumnIndex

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

/-- The actual induced pairs separate the columns. -/
theorem column_separate [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hl : ∀ i, ∃ k : List Γ, PairSeries (f i) T ⊤ k ∧ (∀ a ∈ k, Member I Z χ (T a)) ∧ (∀ x, ((k.map T).map (fun Y => R Y x)).sum = R (f i) x))
    (ho : ∀ i, ∃ x, 0 < R (f i) x)
    (ha : ∀ i x, R (f i) x ≤ 1)
    (hd : ∀ i j x, 0 < R (f i) x → 0 < R (f j) x → i = j)
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → HCModule.Equivalent M N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (Nat.card L)) :
    ∀ i j, HCModule.Equivalent (f i) (f j) → i = j := by
  have hm := column_simple f R hl ho ha hd hp he h
  intro i j e
  exact column_index f R hd hp he i j (hm i) (hm j) e (fun x => le_rfl) (fun x => le_rfl)

end BMSZ.Counting.Continuation.AV.Packet
