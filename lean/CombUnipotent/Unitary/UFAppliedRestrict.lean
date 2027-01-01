import CombUnipotent.Unitary.UFAppliedReal
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFFixedModel
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {G V W : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Restriction to the smooth space preserves positive homogeneity. -/
theorem compactTestNorm_comp_real_smul (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (j : W →ₗᵢ[ℝ] V) (b : ℝ) (v : W) (hb : 0 < b) : (compactTestNorm U P H a ∘ j) (b • v) = b * (compactTestNorm U P H a ∘ j) v := by
  change compactTestNorm U P H a (j (b • v)) =
    b * compactTestNorm U P H a (j v)
  rw [map_smul, compactTestNorm_real_smul U P H a b (j v) hb]

end BMSZ.Theory.Paper.JAMS
