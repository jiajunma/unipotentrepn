import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.SeriesColumnNonempty
import CombUnipotent.Annihilator.SeriesColumnRepresentatives
import CombUnipotent.Annihilator.SeriesColumnDouble
import CombUnipotent.Annihilator.SeriesMassTwo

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

/-- A nonempty disjoint multiplicity one column has exactly one occurrence. -/
theorem column_single [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ)
    (hl : ∀ i, ∃ k : List Γ, PairSeries (f i) T ⊤ k ∧ (∀ a ∈ k, Member I Z χ (T a)) ∧ (∀ x, ((k.map T).map (fun Y => R Y x)).sum = R (f i) x))
    (ho : ∀ i, ∃ x, 0 < R (f i) x)
    (ha : ∀ i x, R (f i) x ≤ 1)
    (hd : ∀ i j x, 0 < R (f i) x → 0 < R (f j) x → i = j)
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (Nat.card L))
    (i : L)
    (k : List Γ)
    (ht : ∀ a ∈ k, Member I Z χ (T a))
    (hs : ∀ x, ((k.map T).map (fun Y => R Y x)).sum = R (f i) x) :
    ∃ a, k = [a] := by
  have hne : k ≠ [] := column_nonempty R (ho i) hs
  cases k with
  | nil => exact (hne rfl).elim
  | cons a t =>
      cases t with
      | nil => exact ⟨a, rfl⟩
      | cons b l =>
          obtain ⟨g, hm, hb⟩ := column_representatives f R hl ho
          exfalso
          exact column_double f R hd hp he g hm hb h ha i
            (X := T a) (Y := T b) (ht a (by simp)) (ht b (by simp))
            (fun x => (mass_two (Y := T a) (V := T b) (l := l.map T) R x).trans (hs x).le)

end BMSZ.Counting.Continuation.AV.Packet
