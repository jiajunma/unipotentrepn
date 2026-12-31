import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixSingle
import CombUnipotent.Annihilator.SeriesSpanIdentify

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Independence and the sector bound force singleton columns. -/
theorem matrix_permutation (ks : L → List Γ)
    (s : Set Γ)
    [Finite L] [Finite s]
    (hk : ∀ i a, a ∈ ks i → a ∈ s)
    (hi : LinearIndependent ℂ (fun i ↦ classOf (ks i)))
    (hc : Nat.card s ≤ Nat.card L)
    (r : L → Ω → ℕ)
    (p : Γ → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ p a x)).sum = r i x)
    (ho : ∀ i, ∃ x, 0 < r i x)
    (hu : ∀ i x, r i x ≤ 1)
    (hs : ∀ i j a, a ∈ ks i → a ∈ ks j → ∀ x, 0 < r i x ↔ 0 < r j x)
    (hp : ∀ i a, a ∈ ks i → ∃ x, 0 < p a x) :
    ∀ i, ∃ a, ks i = [a] := by
  exact matrix_single ks r p hv ho hu hs hp (span_identify ks s hk hi hc)

end BMSZ.Counting.Continuation.AV.Packet
