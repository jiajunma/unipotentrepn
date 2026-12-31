import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanMatch
import CombUnipotent.Annihilator.SeriesSpanKeep

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Two tests of equal column rank agree at each occurrence in that column. -/
theorem span_constant (ks : L → List Γ)
    (r : L → Ω → ℕ)
    (hr : ∀ i j a, a ∈ ks i → a ∈ ks j → r i = r j)
    (p : Γ → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ p a x)).sum = r i x)
    (ht : ∀ u v : Γ → ℕ, (∀ i, ((ks i).map u).sum = ((ks i).map v).sum) → ∀ i a, a ∈ ks i → u a = v a)
    (i : L) (a : Γ) (ha : a ∈ ks i)
    (x y : Ω)
    (he : r i x = r i y) :
    p a x = p a y := by
  have h := ht (rowPart ks r i (fun b ↦ p b x))
    (rowPart ks r i (fun b ↦ p b y))
    (span_match ks r hr p hv i x y he) i a ha
  rw [span_keep ks r i i (fun b ↦ p b x) rfl a ha,
    span_keep ks r i i (fun b ↦ p b y) rfl a ha] at h
  exact h

end BMSZ.Counting.Continuation.AV.Packet
