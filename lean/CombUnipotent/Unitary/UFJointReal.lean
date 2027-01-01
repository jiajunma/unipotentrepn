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

/-- A complex isometry gives a real isometry on the same vectors. -/
theorem paired_orbit_real (L : V ≃ₗᵢ[ℂ] V) : ∃ A : V ≃ₗᵢ[ℝ] V, ∀ x, A x = L x := by
  refine ⟨{ toLinearEquiv := L.toLinearEquiv.restrictScalars ℝ, norm_map' := L.norm_map }, ?_⟩
  intro x
  rfl

end BMSZ.Theory.Paper.JAMS
