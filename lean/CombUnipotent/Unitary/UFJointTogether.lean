import CombUnipotent.Unitary.UFJointHull
import CombUnipotent.Unitary.UFJointFixed
import CombUnipotent.Unitary.UFJointOrthogonal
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

/-- The pair of separate projections belongs to one closed orbit hull. -/
theorem paired_orbit_together [CompleteSpace E] [CompleteSpace F] (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (D : K →* (WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (E × F))) (hD : ∀ k, D k = pairedOrbitAction R S k) (P : E →L[ℝ] E) (Q : F →L[ℝ] F) (hp : ∀ x, P x ∈ realFixedSpace R) (ho : ∀ x, ∀ z ∈ realFixedSpace R, inner ℝ (x - P x) z = 0) (hq : ∀ y, Q y ∈ realFixedSpace S) (ht : ∀ y, ∀ z ∈ realFixedSpace S, inner ℝ (y - Q y) z = 0) (x : E) (y : F) : WithLp.toLp 2 (P x, Q y) ∈ realOrbitHull D (WithLp.toLp 2 (x, y)) := by
  refine paired_orbit_hull D (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (P x, Q y)) ?_ ?_
  · exact (paired_orbit_fixed_iff R S D hD (P x) (Q y)).2 ⟨hp x, hq y⟩
  · exact paired_orbit_orthogonal R S D hD P Q ho ht x y

end BMSZ.Theory.Paper.JAMS
