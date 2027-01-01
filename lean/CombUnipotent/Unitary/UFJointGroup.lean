import CombUnipotent.Unitary.UFJointId
import CombUnipotent.Unitary.UFJointComp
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

/-- The diagonal group action is unitary on the Hilbert sum. -/
theorem paired_orbit_action (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F))  : ∃ D : K →* (WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (E × F)), ∀ k, D k = pairedOrbitAction R S k := by
  refine ⟨{ toFun := pairedOrbitAction R S, map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · apply LinearIsometryEquiv.ext
    intro z
    exact paired_orbit_one R S z
  · intro g k
    apply LinearIsometryEquiv.ext
    intro z
    exact paired_orbit_mul R S g k z
  · intro k
    rfl

end BMSZ.Theory.Paper.JAMS
