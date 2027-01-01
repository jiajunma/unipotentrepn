import CombUnipotent.Unitary.UFJointPair
import CombUnipotent.Unitary.UFJointOutput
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

/-- Reading a translated pair uses the same group element in each component. -/
theorem paired_orbit_read (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (D : K →* (WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (E × F))) (hD : ∀ k, D k = pairedOrbitAction R S k) (A : E →L[ℝ] X) (B : F →L[ℝ] Y) (x : E) (y : F) (k : K) : pairedOrbitOutput A B (D k (WithLp.toLp 2 (x, y))) = (A (R k x), B (S k y)) := by
  rw [hD k, paired_orbit_apply, paired_orbit_output]

end BMSZ.Theory.Paper.JAMS
