import CombUnipotent.Unitary.UFTestScalar
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFFixedModel
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {G V W : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The actual test is homogeneous for positive real scalars. -/
theorem compactTestNorm_real_smul (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (b : ℝ) (v : V) (hb : 0 < b) :
    compactTestNorm U P H a (b • v) = b * compactTestNorm U P H a v := by
  simpa [abs_of_pos hb] using
    (compactTestNorm_smul U P H a (b : ℂ) v)

end BMSZ.Theory.Paper.JAMS
