import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanRecover

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- The column totals determine both tests at every occurrence. -/
theorem span_identify (ks : L → List Γ)
    (s : Set Γ)
    [Finite L] [Finite s]
    (hk : ∀ i a, a ∈ ks i → a ∈ s)
    (hi : LinearIndependent ℂ (fun i ↦ classOf (ks i)))
    (hc : Nat.card s ≤ Nat.card L) :
    ∀ u v : Γ → ℕ, (∀ i, ((ks i).map u).sum = ((ks i).map v).sum) → ∀ i a, a ∈ ks i → u a = v a := by
  intro u v he i a ha
  exact span_recover ks s hk hi hc u v he a (hk i a ha)

end BMSZ.Counting.Continuation.AV.Packet
