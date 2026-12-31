import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanOccurs

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Every detected occurrence has rank one somewhere. -/
theorem matrix_positive
    (ks : L → List Γ)
    (r : L → Ω → ℕ)
    (p : Γ → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ p a x)).sum = r i x)
    (hu : ∀ i x, r i x ≤ 1)
    (hp : ∀ i a, a ∈ ks i → ∃ x, 0 < p a x)
    (i : L) (a : Γ) (ha : a ∈ ks i) :
    ∃ x, r i x = 1 ∧ p a x = 1 := by
  obtain ⟨x, hx⟩ := hp i a ha
  have hle := span_occurs ks r p hv i a ha x
  have hru := hu i x
  refine ⟨x, ?_⟩
  constructor <;> omega

end BMSZ.Counting.Continuation.AV.Packet
