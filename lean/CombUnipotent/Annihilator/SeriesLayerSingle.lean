import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesLayerRepresentatives
import CombUnipotent.Annihilator.SeriesMassNonempty
import CombUnipotent.Annihilator.SeriesMassTwo
import CombUnipotent.Annihilator.SeriesRankDouble
import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.Foundations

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

/-- There is precisely one occurrence in each simultaneous filtration. -/
theorem layer_single [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π)
    (hl : ∀ i, ∃ k : List Γ, PairSeries (f i) T ⊤ k ∧ (∀ a ∈ k, Member I Z χ (T a)) ∧ (∀ x, ((k.map T).map (fun Y => R Y x)).sum = R (f i) x))
    (hr : ∀ i x, R (f i) x = (if π x = i then 1 else 0))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (Nat.card L))
    (i : L) (k : List Γ)
    (ht : ∀ a ∈ k, Member I Z χ (T a))
    (hs : ∀ x, ((k.map T).map (fun Y => R Y x)).sum = R (f i) x) :
    ∃ a, k = [a] := by
  have hne : k.map T ≠ [] :=
    mass_nonempty R π ho i (k.map T) (fun x => (hs x).trans (hr i x))
  cases k with
  | nil => exact (hne rfl).elim
  | cons a k =>
    cases k with
    | nil => exact ⟨a, rfl⟩
    | cons b s =>
      obtain ⟨g, hm, hb⟩ := layer_representatives f R π ho hl hr
      exact (count_double (X := T a) (Y := T b) g R π hm hp he hb h i
        (ht a (by simp)) (ht b (by simp))
        (fun x => (mass_two (Y := T a) (V := T b) (l := s.map T) R x).trans
          (le_of_eq ((hs x).trans (hr i x))))).elim

end BMSZ.Counting.Continuation.AV.Packet
