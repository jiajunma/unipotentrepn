import CombUnipotent.Unitary.UFJointJoint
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

/-- The scalar is independent of the vector input and the projected vector test is linear. -/
theorem paired_orbit_linear_input [CompleteSpace E] [CompleteSpace F] (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (A : E →L[ℝ] X) (B : F →L[ℝ] Y) (C : W →L[ℝ] F) (x : E) : ∃ (a : X) (L : W →L[ℝ] Y), (∃ u ∈ realFixedSpace R, A u = a) ∧ (∀ w, ∃ u ∈ realFixedSpace S, B u = L w) ∧ ∀ w, (a, L w) ∈ closure (convexHull ℝ (Set.range fun k => (A (R k x), B (S k (C w))))) := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := paired_orbit_simultaneous R S A B
  refine ⟨A (P x), B.comp (Q.comp C), ⟨P x, hP x, rfl⟩, ?_, ?_⟩
  · intro w
    exact ⟨Q (C w), hQ (C w), rfl⟩
  · intro w
    exact hPQ x (C w)

end BMSZ.Theory.Paper.JAMS
