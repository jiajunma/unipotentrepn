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

/-- A normalized unitary test has contractive norm. -/
theorem column_mass_norm (U : K →* (V ≃ₗᵢ[ℂ] V)) (b : K → ℝ) (h₀ : ∀ k, 0 ≤ b k) (m : ℕ) (c : ℝ) (hc : 0 < c) (N : V →L[ℝ] V) (w : V) (hm : compactMean (fun k => b k ^ m) (fun k => U k w) c (N w)) : ‖N w‖ ≤ ‖w‖ := by
  refine compact_mean_norm w (fun k => b k ^ m) (fun k => U k w) c (N w)
    (fun k => pow_nonneg (h₀ k) m) hc hm ?_
  intro k
  exact le_of_eq ((U k).norm_map w)

end BMSZ.Theory.Paper.JAMS
