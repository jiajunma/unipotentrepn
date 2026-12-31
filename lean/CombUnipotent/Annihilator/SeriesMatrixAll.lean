import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixPositive
import CombUnipotent.Annihilator.SeriesMatrixEqual

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- All occurrences contribute at every supported orbit of their column. -/
theorem matrix_all (ks : L → List Γ)
    (r : L → Ω → ℕ)
    (p : Γ → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ p a x)).sum = r i x)
    (hu : ∀ i x, r i x ≤ 1)
    (hs : ∀ i j a, a ∈ ks i → a ∈ ks j → ∀ x, 0 < r i x ↔ 0 < r j x)
    (hp : ∀ i a, a ∈ ks i → ∃ x, 0 < p a x)
    (ht : ∀ u v : Γ → ℕ, (∀ i, ((ks i).map u).sum = ((ks i).map v).sum) → ∀ i a, a ∈ ks i → u a = v a)
    (i : L) (a : Γ) (ha : a ∈ ks i)
    (x : Ω)
    (hx : 0 < r i x) :
    p a x = 1 := by
  obtain ⟨y, hy, he⟩ := matrix_positive ks r p hv hu hp i a ha
  have hy' : 0 < r i y := by omega
  exact (matrix_equal ks r p hv hu hs ht i a ha x y hx hy').trans he

end BMSZ.Counting.Continuation.AV.Packet
