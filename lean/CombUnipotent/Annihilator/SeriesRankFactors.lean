import CombUnipotent.Annihilator.PairSeries
import CombUnipotent.Annihilator.SeriesPairConstituents

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- A block condition on each full induction implies the condition on its series. -/
theorem count_factors (f : L → HCModule S)
    (hl : ∀ i, ∃ l, Series (f i) l)
    (hb : ∀ i, InBlock I Z χ (f i)) :
    ∀ i, ∃ l, Series (f i) l ∧ ∀ Y ∈ l, Member I Z χ Y := by
  intro i
  obtain ⟨l, t⟩ := hl i
  exact ⟨l, t, series_constituents t (hb i)⟩

end BMSZ.Counting.Continuation.AV.Packet
