import CombUnipotent.Unitary.UFJointTogether
import CombUnipotent.Unitary.UFJointRange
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

/-- One convex hull simultaneously approximates the two projected tests. -/
theorem paired_orbit_tests [CompleteSpace E] [CompleteSpace F] (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (D : K →* (WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (E × F))) (hD : ∀ k, D k = pairedOrbitAction R S k) (P : E →L[ℝ] E) (Q : F →L[ℝ] F) (hp : ∀ x, P x ∈ realFixedSpace R) (ho : ∀ x, ∀ z ∈ realFixedSpace R, inner ℝ (x - P x) z = 0) (hq : ∀ y, Q y ∈ realFixedSpace S) (ht : ∀ y, ∀ z ∈ realFixedSpace S, inner ℝ (y - Q y) z = 0) (A : E →L[ℝ] X) (B : F →L[ℝ] Y) (x : E) (y : F) : (A (P x), B (Q y)) ∈ closure (convexHull ℝ (Set.range fun k => (A (R k x), B (S k y)))) := by
  have hv := paired_orbit_together R S D hD P Q hp ho hq ht x y
  change WithLp.toLp 2 (P x, Q y) ∈
    closure (convexHull ℝ (Set.range (fun k => D k (WithLp.toLp 2 (x, y))))) at hv
  have h := closed_hull_image _ (pairedOrbitOutput A B) _ hv
  rw [paired_orbit_output A B (P x) (Q y),
    paired_orbit_range R S D hD A B x y] at h
  exact h

end BMSZ.Theory.Paper.JAMS
