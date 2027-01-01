import CombUnipotent.Unitary.UFJointCoord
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

/-- The identity of the group fixes every pair. -/
theorem paired_orbit_one (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F))
    (z : WithLp 2 (E × F)) :
    pairedOrbitAction R S 1 z = z := by
  apply WithLp.ofLp_injective 2
  rw [paired_orbit_coordinates, map_one R, map_one S]
  rfl

end BMSZ.Theory.Paper.JAMS
