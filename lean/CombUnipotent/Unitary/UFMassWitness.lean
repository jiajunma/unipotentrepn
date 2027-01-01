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

/-- Scaling retains the actual fixed witnesses. -/
theorem column_mass_scale_fixed (S : K →* (F ≃ₗᵢ[ℝ] F)) (B : F →L[ℝ] W) (L : W →L[ℝ] W) (hf : (∀ w, ∃ y ∈ realFixedSpace S, B y = L w)) (c : ℝ) : ∀ w, ∃ y ∈ realFixedSpace S, B y = (c⁻¹ • L) w := by
  intro w
  obtain ⟨y, hy, hby⟩ := hf w
  refine ⟨c⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
  rw [map_smul, hby] <;> rfl

end BMSZ.Theory.Paper.JAMS
