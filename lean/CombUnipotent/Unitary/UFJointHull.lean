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

/-- A fixed vector with the projection equations lies in the closed orbit hull. -/
theorem paired_orbit_hull [CompleteSpace E] (R : K →* (E ≃ₗᵢ[ℝ] E)) (x : E) (a : E)
    (ha : a ∈ realFixedSpace R)
    (h : ∀ z ∈ realFixedSpace R, inner ℝ (x - a) z = 0) :
    a ∈ realOrbitHull R x := by
  letI : CompleteSpace (realFixedSpace R) :=
    completeSpace_coe_iff_isComplete.mpr (realFixedSpace_closed R).isComplete
  rw [← Submodule.eq_starProjection_of_mem_of_inner_eq_zero ha h]
  exact realOrbitHull_projection R x

end BMSZ.Theory.Paper.JAMS
