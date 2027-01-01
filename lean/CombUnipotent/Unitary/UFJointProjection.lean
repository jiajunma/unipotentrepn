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

/-- The fixed projection is continuous linear and has the orthogonality law. -/
theorem paired_orbit_projection [CompleteSpace E] (R : K →* (E ≃ₗᵢ[ℝ] E))  : ∃ P : E →L[ℝ] E, (∀ x, P x ∈ realFixedSpace R) ∧ ∀ x, ∀ z ∈ realFixedSpace R, inner ℝ (x - P x) z = 0 := by
  letI : CompleteSpace (realFixedSpace R) :=
    completeSpace_coe_iff_isComplete.mpr (realFixedSpace_closed R).isComplete
  refine ⟨(realFixedSpace R).starProjection, ?_, ?_⟩
  · intro x
    exact Submodule.starProjection_apply_mem (realFixedSpace R) x
  · intro x z hz
    exact realOrbitHull_orthogonal R x _ (realOrbitHull_projection R x) z hz

end BMSZ.Theory.Paper.JAMS
