import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanKeep
import CombUnipotent.Annihilator.SeriesSpanDiscard

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- The row restriction is constant in its choice on a whole column. -/
theorem span_retain_list
    (ks : L → List Γ)
    (r : L → Ω → ℕ)
    (hr : ∀ i j a, a ∈ ks i → a ∈ ks j → r i = r j)
    (i j : L)
    (u : Γ → ℕ) :
    (ks j).map (rowPart ks r i u) = (ks j).map (fun a ↦ if r j = r i then u a else 0) := by
  apply List.map_congr_left
  intro a ha
  by_cases hji : r j = r i
  · rw [if_pos hji]
    exact span_keep ks r i j u hji a ha
  · rw [if_neg hji]
    exact span_discard ks r hr i j u hji a ha

end BMSZ.Counting.Continuation.AV.Packet
