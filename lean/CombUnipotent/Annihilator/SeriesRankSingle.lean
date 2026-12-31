import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankNonzero
import CombUnipotent.Annihilator.SeriesRankRepresentatives
import CombUnipotent.Annihilator.SeriesRankDouble
import CombUnipotent.Annihilator.SeriesRankTwo
import CombUnipotent.Annihilator.SeriesPairBottom

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Every series with detected constituents has exactly one step. -/
theorem count_single [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π)
    (hz : ∀ M : HCModule S, Subsingleton M.M.V → ∀ x, R M x = 0)
    (ha : ∀ U X Y : HCModule S, Short U X Y → Y.Simple → ∀ x, R Y x + R U x = R X x)
    (hl : ∀ i, ∃ l, Series (f i) l ∧ ∀ Y ∈ l, Member I Z χ Y)
    (hr : ∀ i x, R (f i) x = (if π x = i then 1 else 0))
    (hp : ∀ M : HCModule S, Member I Z χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : HCModule S, Member I Z χ M → Member I Z χ N → M.Equivalent N → ∀ x, R M x = R N x)
    (h : ListBound I Z χ (Nat.card L))
    (i : L) (l : List (HCModule S)) (t : Series (f i) l)
    (ht : ∀ Y ∈ l, Member I Z χ Y) :
    ∃ Y, l = [Y] := by
  cases l with
  | nil =>
      exact ((count_nonzero f R π ho hz hr i) (series_bottom t)).elim
  | cons Y tl =>
      cases tl with
      | nil =>
          exact ⟨Y, rfl⟩
      | cons V tl' =>
          obtain ⟨g, hm, hb⟩ := count_representatives f R π ho hz ha hl hr
          have hY : Member I Z χ Y := ht Y (by simp)
          have hV : Member I Z χ V := ht V (by simp)
          exfalso
          apply count_double g R π hm hp he hb h i hY hV
          intro x
          have htwo := count_two R ha t x
          rw [hr i x] at htwo
          exact htwo

end BMSZ.Counting.Continuation.AV.Packet
