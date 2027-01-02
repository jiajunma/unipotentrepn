import CombUnipotent.LeviExtension.InducedHomeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The inverse product formula is continuous. -/
theorem levi_home_inverse [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E] (L : Subgroup H) (P : Subgroup H) (w : E → H) (r : P → E) (cw : Continuous w) (cr : Continuous r) (k : ∀ p : P, p.val * (w (r p))⁻¹ ∈ L) : Continuous (fun p : P => ((⟨p.val * (w (r p))⁻¹, k p⟩ : L), r p)) := by
  apply Continuous.prodMk
  · exact (continuous_subtype_val.mul (cw.comp cr).inv).subtype_mk (fun p => k p)
  · exact cr

end BMSZ.Theory.LeviExtension
