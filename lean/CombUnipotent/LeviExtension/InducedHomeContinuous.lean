import CombUnipotent.LeviExtension.InducedHomeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The forward product map is continuous. -/
theorem levi_home_continuous [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E] (L : Subgroup H) (P : Subgroup H) (w : E → H) (r : P → E) (cw : Continuous w) (h : ∀ (g : L) (a : E), g.val * w a ∈ P) : Continuous (fun x : L × E => (⟨x.1.val * w x.2, h x.1 x.2⟩ : P)) := by
  exact ((continuous_subtype_val.comp continuous_fst).mul (cw.comp continuous_snd)).subtype_mk (fun x => h x.1 x.2)

end BMSZ.Theory.LeviExtension
