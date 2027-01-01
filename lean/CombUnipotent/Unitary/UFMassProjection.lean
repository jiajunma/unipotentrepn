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

/-- The orthogonal projection retains every orbit hull witness. -/
theorem column_mass_projection [CompleteSpace E] (R : K →* (E ≃ₗᵢ[ℝ] E))  : ∃ P : E →L[ℝ] E, (∀ x, P x ∈ realFixedSpace R) ∧ (∀ x, ∀ z ∈ realFixedSpace R, inner ℝ (x - P x) z = 0) ∧ ∀ x, P x ∈ realOrbitHull R x := by
  letI : CompleteSpace (realFixedSpace R) :=
    completeSpace_coe_iff_isComplete.mpr (realFixedSpace_closed R).isComplete
  refine ⟨(realFixedSpace R).starProjection, ?_, ?_, ?_⟩
  · intro x
    exact Submodule.starProjection_apply_mem (realFixedSpace R) x
  · intro x z hz
    exact realOrbitHull_orthogonal R x _ (realOrbitHull_projection R x) z hz
  · intro x
    exact realOrbitHull_projection R x

end BMSZ.Theory.Paper.JAMS
