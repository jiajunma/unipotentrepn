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
import CombUnipotent.Unitary.UFMassCancel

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

/-- A simultaneous weighted convex pair gives the normalized mean. -/
theorem column_mass_mean (c : ℝ) (hc : 0 < c) (L : W →L[ℝ] W) (t : K → ℝ) (Y : K → W → W) (w : W) (hj : (c, L w) ∈ closure (convexHull ℝ (Set.range fun k => (t k, t k • Y k w)))) : compactMean t (fun k => Y k w) c ((c⁻¹ • L) w) := by
  unfold compactMean
  rw [column_mass_cancel c hc L w]
  exact hj

end BMSZ.Theory.Paper.JAMS
