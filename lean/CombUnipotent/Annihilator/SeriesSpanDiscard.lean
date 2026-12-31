import CombUnipotent.Annihilator.SeriesSpanForms

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- A different column group has no retained row. -/
theorem span_discard
    (ks : L → List Γ)
    (r : L → Ω → ℕ)
    (hr : ∀ i j a, a ∈ ks i → a ∈ ks j → r i = r j)
    (i j : L)
    (u : Γ → ℕ)
    (hji : r j ≠ r i) (a : Γ) (ha : a ∈ ks j) :
    rowPart ks r i u a = 0 := by
  unfold rowPart
  apply if_neg
  rintro ⟨k, hk, e⟩
  exact hji ((hr j k a ha hk).trans e)

end BMSZ.Counting.Continuation.AV.Packet
