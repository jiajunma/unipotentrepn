import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesMassNonempty
import CombUnipotent.Annihilator.SeriesMassRepresentatives
import CombUnipotent.Annihilator.SeriesMassTwo
import CombUnipotent.Annihilator.SeriesRankDouble

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- A list of actual factors with the prescribed coefficient sum has exactly one term. -/
theorem mass_single [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π)
    (hl : ∀ i, ∃ l, Series (f i) l ∧ (∀ Y ∈ l, Member I Z χ Y) ∧ ∀ x, ((l).map (fun Y => R Y x)).sum = R (f i) x)
    (hr : ∀ i x, R (f i) x = (if π x = i then 1 else 0))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (Nat.card L))
    (i : L) (l : List (HCModule S))
    (ht : ∀ Y ∈ l, Member I Z χ Y)
    (hs : ∀ x, ((l).map (fun Y => R Y x)).sum = R (f i) x) :
    ∃ Y, l = [Y] := by
  have hsum : ∀ x, ((l).map (fun Y => R Y x)).sum = (if π x = i then 1 else 0) := fun x => (hs x).trans (hr i x)
  have hne := mass_nonempty R π ho i l hsum
  cases l with
  | nil => exact (hne rfl).elim
  | cons Y t =>
    cases t with
    | nil => exact ⟨Y, rfl⟩
    | cons V l' =>
      obtain ⟨g, hm, hb⟩ := mass_representatives f R π ho hl hr
      have hy : Member I Z χ Y := ht Y (by simp)
      have hv : Member I Z χ V := ht V (by simp)
      have hle : ∀ x, R Y x + R V x ≤ (if π x = i then 1 else 0) := fun x =>
        le_trans (mass_two (Y := Y) (V := V) (l := l') R x) (le_of_eq ((hs x).trans (hr i x)))
      exact (count_double g R π hm hp he hb h i (X := Y) (Y := V) hy hv hle).elim

end BMSZ.Counting.Continuation.AV.Packet
