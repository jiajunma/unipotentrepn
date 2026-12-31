import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankNonzero
import CombUnipotent.Annihilator.SeriesRankFirst

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Choose detected simple representatives of the given rank fibres. -/
theorem count_representatives [Finite L] (f : L → HCModule S)
    (R : HCModule S → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π)
    (hz : ∀ M : HCModule S, Subsingleton M.M.V → ∀ x, R M x = 0)
    (ha : ∀ U X Y : HCModule S, Short U X Y → Y.Simple → ∀ x, R Y x + R U x = R X x)
    (hl : ∀ i, ∃ l, Series (f i) l ∧ ∀ Y ∈ l, Member I Z χ Y)
    (hr : ∀ i x, R (f i) x = (if π x = i then 1 else 0)) :
    ∃ g : L → HCModule S, (∀ i, Member I Z χ (g i)) ∧
      ∀ i x, R (g i) x ≤ (if π x = i then 1 else 0) := by
  classical
  have hn := count_nonzero f R π ho hz hr
  have h : ∀ i, ∃ Y : HCModule S, Member I Z χ Y ∧
      ∀ x, R Y x ≤ (if π x = i then 1 else 0) := by
    intro i
    obtain ⟨Y, hY, hRY⟩ := count_first R ha (f i) (hn i) (hl i)
    refine ⟨Y, hY, ?_⟩
    intro x
    simpa only [hr i x] using hRY x
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice h
  exact ⟨g, fun i => (hg i).1, fun i x => (hg i).2 x⟩

end BMSZ.Counting.Continuation.AV.Packet
