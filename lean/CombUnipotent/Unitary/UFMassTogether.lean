import CombUnipotent.Unitary.UFOrbitProjection
import CombUnipotent.Unitary.UFOrbitClosed
import CombUnipotent.Unitary.UFOrbitFixed
import CombUnipotent.Unitary.UFPowerResult
import CombUnipotent.Unitary.UFMeanNorm
import CombUnipotent.Unitary.UFMeanTest
import CombUnipotent.Unitary.UFMeanError
import CombUnipotent.Unitary.UFActionTest
import CombUnipotent.Unitary.UFPeakPower
import CombUnipotent.Unitary.UFPeakBound
import CombUnipotent.Unitary.UFPeakPositive
import CombUnipotent.Unitary.UFMassProjection
import CombUnipotent.Unitary.UFJointProjection
import CombUnipotent.Unitary.UFJointGroup
import CombUnipotent.Unitary.UFJointTests

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Module
open scoped Classical InnerProductSpace Topology

variable {K E F W I V H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- One scalar vector works for all joint vector tests. -/
theorem column_mass_joint [CompleteSpace E] [CompleteSpace F] (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (A : E →L[ℝ] ℝ) (B : F →L[ℝ] W) (C : W →L[ℝ] F) (x : E)  : ∃ (z : E) (L : W →L[ℝ] W), z ∈ realOrbitHull R x ∧ z ∈ realFixedSpace R ∧ (∀ w, ∃ y ∈ realFixedSpace S, B y = L w) ∧ ∀ w, (A z, L w) ∈ closure (convexHull ℝ (Set.range fun k => (A (R k x), B (S k (C w))))) := by
  obtain ⟨P, hp, ho, hu⟩ := column_mass_projection R
  obtain ⟨Q, hq, ht⟩ := paired_orbit_projection S
  obtain ⟨D, hD⟩ := paired_orbit_action R S
  refine ⟨P x, B.comp (Q.comp C), hu x, hp x, ?_, ?_⟩
  · intro w
    exact ⟨Q (C w), hq (C w), rfl⟩
  · intro w
    exact paired_orbit_tests R S D hD P Q hp ho hq ht A B x (C w)

end BMSZ.Theory.Paper.JAMS
