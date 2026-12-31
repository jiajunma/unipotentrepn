import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanFull
import CombUnipotent.Annihilator.SeriesSpanCompare

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Sector counts recover a rank function on all retained labels. -/
theorem span_recover (ks : L → List Γ)
    (s : Set Γ)
    [Finite L] [Finite s]
    (hk : ∀ i a, a ∈ ks i → a ∈ s)
    (hi : LinearIndependent ℂ (fun i ↦ classOf (ks i)))
    (hc : Nat.card s ≤ Nat.card L)
    (u v : Γ → ℕ)
    (he : ∀ i, ((ks i).map u).sum = ((ks i).map v).sum) :
    ∀ a ∈ s, u a = v a := by
  intro a ha
  exact span_compare ks s (span_full ks s hk hi hc) u v he a ha

end BMSZ.Counting.Continuation.AV.Packet
