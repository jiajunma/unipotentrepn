import CombUnipotent.Unitary.UFJointModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K E F X Y W V : Type} [Group K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Evaluation in the ordinary product reads both coordinates. -/
theorem paired_orbit_output (A : E →L[ℝ] X) (B : F →L[ℝ] Y) (x : E) (y : F) : pairedOrbitOutput A B (WithLp.toLp 2 (x, y)) = (A x, B y) := by
  simp [pairedOrbitOutput]

end BMSZ.Theory.Paper.JAMS
