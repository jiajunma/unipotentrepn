import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesRankHead
import CombUnipotent.Annihilator.SeriesPairBottom

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- Pick a packet member inside any nonzero series with the required rank bound. -/
theorem count_first (R : HCModule S → Ω → ℕ)
    (ha : ∀ U X Y : HCModule S, Short U X Y → Y.Simple → ∀ x, R Y x + R U x = R X x)
    (X : HCModule S) (hn : ¬ Subsingleton X.M.V)
    (hl : ∃ l, Series X l ∧ ∀ Y ∈ l, Member I Z χ Y) :
    ∃ Y : HCModule S, Member I Z χ Y ∧ ∀ x, R Y x ≤ R X x := by
  rcases hl with ⟨l, t, hmem⟩
  cases l with
  | nil =>
      exact (hn (series_bottom t)).elim
  | cons Y l =>
      refine ⟨Y, hmem Y (by simp), ?_⟩
      exact count_head R ha t

end BMSZ.Counting.Continuation.AV.Packet
