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

/-- The residual inner product splits over the two coordinates. -/
theorem paired_orbit_residual_inner (x : E) (y : F) (a : E) (b : F) (z : WithLp 2 (E × F)) : inner ℝ (WithLp.toLp 2 (x, y) - WithLp.toLp 2 (a,b)) z = inner ℝ (x-a) z.fst + inner ℝ (y-b) z.snd := by
  rw [WithLp.prod_inner_apply] <;> rfl

end BMSZ.Theory.Paper.JAMS
