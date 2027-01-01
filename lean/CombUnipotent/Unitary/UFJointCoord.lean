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

/-- The underlying pair of the isometry has the two original actions. -/
theorem paired_orbit_coordinates (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (k : K) (z : WithLp 2 (E × F)) : (pairedOrbitAction R S k z).ofLp = (R k z.fst, S k z.snd) := by
  rfl

end BMSZ.Theory.Paper.JAMS
