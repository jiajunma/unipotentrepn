import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesMatrixLengthOne

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Each column list consists of precisely one occurrence. -/
theorem matrix_single
    (ks : L → List Γ)
    (r : L → Ω → ℕ)
    (p : Γ → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ p a x)).sum = r i x)
    (ho : ∀ i, ∃ x, 0 < r i x)
    (hu : ∀ i x, r i x ≤ 1)
    (hs : ∀ i j a, a ∈ ks i → a ∈ ks j → ∀ x, 0 < r i x ↔ 0 < r j x)
    (hp : ∀ i a, a ∈ ks i → ∃ x, 0 < p a x)
    (ht : ∀ u v : Γ → ℕ, (∀ i, ((ks i).map u).sum = ((ks i).map v).sum) → ∀ i a, a ∈ ks i → u a = v a) :
    ∀ i, ∃ a, ks i = [a] := by
  intro i
  exact List.length_eq_one_iff.mp (matrix_length_one ks r p hv ho hu hs hp ht i)

end BMSZ.Counting.Continuation.AV.Packet
