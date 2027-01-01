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

/-- A shifted scalar evaluation uses the left inverse translate. -/
theorem column_mass_translate_orbit (R : K →* (E ≃ₗᵢ[ℝ] E)) (A : E →L[ℝ] ℝ) (x : E) (T : K → E →L[ℝ] ℝ) (hT : ∀ h y, T h y = A (R h⁻¹ y)) (b : K → ℝ) (m : ℕ) (hA : ∀ k, A (R k x) = b k ^ m) (h k : K) : T h (R k x) = b (h⁻¹*k) ^ m := by
  rw [hT]
  have hmul : R h⁻¹ (R k x) = R (h⁻¹ * k) x := by
    rw [map_mul]
    rfl
  rw [hmul, hA]

end BMSZ.Theory.Paper.JAMS
