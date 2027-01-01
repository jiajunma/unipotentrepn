import CombUnipotent.Unitary.UFJointTests
import CombUnipotent.Unitary.UFJointGroup
import CombUnipotent.Unitary.UFJointProjection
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

/-- One pair of projections works for every input and both continuous evaluations. -/
theorem paired_orbit_simultaneous [CompleteSpace E] [CompleteSpace F] (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (A : E →L[ℝ] X) (B : F →L[ℝ] Y)  : ∃ (P : E →L[ℝ] E) (Q : F →L[ℝ] F), (∀ x, P x ∈ realFixedSpace R) ∧ (∀ y, Q y ∈ realFixedSpace S) ∧ ∀ x y, (A (P x), B (Q y)) ∈ closure (convexHull ℝ (Set.range fun k => (A (R k x), B (S k y)))) := by
  obtain ⟨P, hp, ho⟩ := paired_orbit_projection R
  obtain ⟨Q, hq, ht⟩ := paired_orbit_projection S
  obtain ⟨D, hD⟩ := paired_orbit_action R S
  refine ⟨P, Q, hp, hq, ?_⟩
  intro x y
  exact paired_orbit_tests R S D hD P Q hp ho hq ht A B x y

end BMSZ.Theory.Paper.JAMS
