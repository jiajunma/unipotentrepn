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

/-- The two orbit evaluations give the prescribed weighted pairs. -/
theorem column_mass_values (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (A : E →L[ℝ] ℝ) (B : F →L[ℝ] W) (C : W →L[ℝ] F) (x : E) (z : E) (L : W →L[ℝ] W) (b : K → ℝ) (m : ℕ) (hA : ∀ k, A (R k x) = b k ^ m) (Y : K → W → W) (hB : ∀ k w, B (S k (C w)) = (b k ^ m) • Y k w) (w : W) (hj : (A z, L w) ∈ closure (convexHull ℝ (Set.range fun k => (A (R k x), B (S k (C w)))))) : (A z, L w) ∈ closure (convexHull ℝ (Set.range fun k => (b k ^ m, (b k ^ m) • Y k w))) := by simpa only [hA, hB] using hj

end BMSZ.Theory.Paper.JAMS
