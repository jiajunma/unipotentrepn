import CombUnipotent.LeviExtension.InducedHomeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The inverse product formula after the forward map is the identity. -/
theorem levi_home_left [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E] (L : Subgroup H) (P : Subgroup H) (w : E → H) (r : P → E) (h : ∀ (g : L) (a : E), g.val * w a ∈ P) (k : ∀ p : P, p.val * (w (r p))⁻¹ ∈ L) (j : ∀ (g : L) (a : E) (hy : g.val * w a ∈ P), r ⟨g.val * w a, hy⟩ = a) : Function.LeftInverse (fun p : P => ((⟨p.val * (w (r p))⁻¹, k p⟩ : L), r p)) (fun x : L × E => (⟨x.1.val * w x.2, h x.1 x.2⟩ : P)) := by
  intro x
  apply Prod.ext
  · apply Subtype.ext
    change (x.1.val * w x.2) * (w (r ⟨x.1.val * w x.2, h x.1 x.2⟩))⁻¹ = x.1.val
    rw [j x.1 x.2 (h x.1 x.2), mul_inv_cancel_right]
  · exact j x.1 x.2 (h x.1 x.2)

end BMSZ.Theory.LeviExtension
