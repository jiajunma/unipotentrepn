import CombUnipotent.Unitary.UFJointInner
import CombUnipotent.Unitary.UFJointFst
import CombUnipotent.Unitary.UFJointSnd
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

/-- The component projections have residual orthogonal to the diagonal fixed space. -/
theorem paired_orbit_orthogonal (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (D : K →* (WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (E × F))) (hD : ∀ k, D k = pairedOrbitAction R S k) (P : E →L[ℝ] E) (Q : F →L[ℝ] F) (ho : ∀ x, ∀ z ∈ realFixedSpace R, inner ℝ (x - P x) z = 0) (ht : ∀ y, ∀ z ∈ realFixedSpace S, inner ℝ (y - Q y) z = 0) (x : E) (y : F) (z : WithLp 2 (E × F)) (hz : z ∈ realFixedSpace D) : inner ℝ (WithLp.toLp 2 (x, y) - WithLp.toLp 2 (P x, Q y)) z = 0 := by
  rw [paired_orbit_residual_inner x y (P x) (Q y) z,
    ho x z.fst (paired_orbit_fixed_fst R S D hD z hz),
    ht y z.snd (paired_orbit_fixed_snd R S D hD z hz), zero_add]

end BMSZ.Theory.Paper.JAMS
