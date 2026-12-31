import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixAll
import CombUnipotent.Annihilator.SeriesMatrixUnit
import CombUnipotent.Annihilator.SeriesMatrixOff

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- A single occurrence carries the full rank row. -/
theorem matrix_row (ks : L → List Γ)
    (r : L → Ω → ℕ)
    (p : Γ → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ p a x)).sum = r i x)
    (hu : ∀ i x, r i x ≤ 1)
    (hs : ∀ i j a, a ∈ ks i → a ∈ ks j → ∀ x, 0 < r i x ↔ 0 < r j x)
    (hp : ∀ i a, a ∈ ks i → ∃ x, 0 < p a x)
    (ht : ∀ u v : Γ → ℕ, (∀ i, ((ks i).map u).sum = ((ks i).map v).sum) → ∀ i a, a ∈ ks i → u a = v a)
    (i : L) (a : Γ) (ha : a ∈ ks i) :
    p a = r i := by
  funext x
  by_cases hx : 0 < r i x
  · exact (matrix_all ks r p hv hu hs hp ht i a ha x hx).trans
      (matrix_unit r hu i x hx).symm
  · have hx0 : r i x = 0 := Nat.eq_zero_of_not_pos hx
    exact (matrix_off ks r p hv i a ha x hx0).trans hx0.symm

end BMSZ.Counting.Continuation.AV.Packet
