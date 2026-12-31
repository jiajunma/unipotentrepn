import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanRestrict

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Total rank after restricting to a fixed group. -/
theorem span_total
    (ks : L → List Γ)
    (r : L → Ω → ℕ)
    (hr : ∀ i j a, a ∈ ks i → a ∈ ks j → r i = r j)
    (p : Γ → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ p a x)).sum = r i x)
    (i j : L)
    (x : Ω) :
    ((ks j).map (rowPart ks r i (fun a ↦ p a x))).sum =
      if r j = r i then r i x else 0 := by
  rw [span_restrict ks r hr i j, hv j x]
  split_ifs with e
  · exact congrFun e x
  · rfl

end BMSZ.Counting.Continuation.AV.Packet
