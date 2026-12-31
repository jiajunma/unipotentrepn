import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanBound

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- The pointwise rank of any occurrence is bounded by its column. -/
theorem span_occurs (ks : L → List Γ) (r : L → Ω → ℕ) (p : Γ → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ p a x)).sum = r i x)
    (i : L) (a : Γ) (ha : a ∈ ks i) (x : Ω) : p a x ≤ r i x := by
  exact (span_bound (fun b ↦ p b x) (ks i) a ha).trans (hv i x).le

end BMSZ.Counting.Continuation.AV.Packet
