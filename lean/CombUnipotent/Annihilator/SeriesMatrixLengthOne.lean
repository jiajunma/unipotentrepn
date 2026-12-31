import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixAll
import CombUnipotent.Annihilator.SeriesMatrixLength
import CombUnipotent.Annihilator.SeriesMatrixUnit

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- The independent column has length one with multiplicity. -/
theorem matrix_length_one (ks : L → List Γ)
    (r : L → Ω → ℕ)
    (p : Γ → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ p a x)).sum = r i x)
    (ho : ∀ i, ∃ x, 0 < r i x)
    (hu : ∀ i x, r i x ≤ 1)
    (hs : ∀ i j a, a ∈ ks i → a ∈ ks j → ∀ x, 0 < r i x ↔ 0 < r j x)
    (hp : ∀ i a, a ∈ ks i → ∃ x, 0 < p a x)
    (ht : ∀ u v : Γ → ℕ, (∀ i, ((ks i).map u).sum = ((ks i).map v).sum) → ∀ i a, a ∈ ks i → u a = v a)
    (i : L) :
    (ks i).length = 1 := by
  obtain ⟨x, hx⟩ := ho i
  have h := matrix_length (ks i) (fun a ↦ p a x)
    (fun a ha ↦ matrix_all ks r p hv hu hs hp ht i a ha x hx)
  exact h.symm.trans ((hv i x).trans (matrix_unit r hu i x hx))

end BMSZ.Counting.Continuation.AV.Packet
