import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanRetainList
import CombUnipotent.Annihilator.SeriesSpanZeros

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- A restricted total is the old total or zero. -/
theorem span_restrict
    (ks : L → List Γ)
    (r : L → Ω → ℕ)
    (hr : ∀ i j a, a ∈ ks i → a ∈ ks j → r i = r j)
    (i j : L)
    (u : Γ → ℕ) :
    ((ks j).map (rowPart ks r i u)).sum =
      if r j = r i then ((ks j).map u).sum else 0 := by
  rw [span_retain_list ks r hr i j u]
  by_cases hji : r j = r i
  · simp only [if_pos hji]
  · simp only [if_neg hji]
    exact span_zeros (ks j)

end BMSZ.Counting.Continuation.AV.Packet
