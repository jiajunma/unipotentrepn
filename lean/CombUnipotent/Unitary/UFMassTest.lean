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

/-- The same mean contracts each specified continuous sublinear test. -/
theorem column_mass_test (U : K →* (V ≃ₗᵢ[ℂ] V)) (b : K → ℝ) (h₀ : ∀ k, 0 ≤ b k) (m : ℕ) (c : ℝ) (hc : 0 < c) (N : V →L[ℝ] V) (w : V) (hm : compactMean (fun k => b k ^ m) (fun k => U k w) c (N w)) (p : V → ℝ) (hp : Continuous p) (ha : ∀ u v, p (u+v) ≤ p u + p v) (hs : ∀ (a : ℝ) (v : V), 0 ≤ a → p (a • v) = a * p v) (hu : ∀ k, p (U k w) ≤ p w) : p (N w) ≤ p w := by
  apply compact_mean_test p hp ha hs w (fun k => b k ^ m) (fun k => U k w)
  all_goals first | exact (fun k => pow_nonneg (h₀ k) m) | exact c | exact N w | exact hc | exact hm | exact hu

end BMSZ.Theory.Paper.JAMS
