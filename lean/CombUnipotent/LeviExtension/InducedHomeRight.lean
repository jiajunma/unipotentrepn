import CombUnipotent.LeviExtension.InducedHomeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The forward product formula after the inverse is the identity. -/
theorem levi_home_right [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E] (L : Subgroup H) (P : Subgroup H) (w : E → H) (r : P → E) (h : ∀ (g : L) (a : E), g.val * w a ∈ P) (k : ∀ p : P, p.val * (w (r p))⁻¹ ∈ L) : Function.RightInverse (fun p : P => ((⟨p.val * (w (r p))⁻¹, k p⟩ : L), r p)) (fun x : L × E => (⟨x.1.val * w x.2, h x.1 x.2⟩ : P)) := by
  intro p
  apply Subtype.ext
  change p.val * (w (r p))⁻¹ * w (r p) = p.val
  rw [mul_assoc, inv_mul_cancel, mul_one]

end BMSZ.Theory.LeviExtension
