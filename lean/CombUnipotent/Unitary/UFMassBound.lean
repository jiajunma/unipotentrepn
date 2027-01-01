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
import CombUnipotent.Unitary.UFMassShift
import CombUnipotent.Unitary.UFMassOrbit
import CombUnipotent.Unitary.UFMassFixed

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

/-- The scalar test of the fixed projection is positive and dominates the tail. -/
theorem column_mass_bound (R : K →* (E ≃ₗᵢ[ℝ] E)) (A : E →L[ℝ] ℝ) (x : E) (z : E) (hz : z ∈ realOrbitHull R x) (hf : z ∈ realFixedSpace R) (b : K → ℝ) (h₀ : ∀ k, 0 ≤ b k) (hu : ∀ k, b k ≤ 1) (O : Set K) (a r : ℝ) (ha : 0 ≤ a) (har : a < r) (hoff : ∀ k, k ∉ O → b k ≤ a) (s : Finset K) (hcov : ∀ k : K, ∃ h ∈ s, r < b (h⁻¹*k)) (m : ℕ) (he : 8 * (s.card : ℝ) * a^m ≤ r^m) (hA : ∀ k, A (R k x) = b k ^ m)  : 0 < (A z) ∧ (A z) ≤ 1 ∧ 0 ≤ a^m ∧ 8 * a^m ≤ (A z) ∧ ∀ k, k ∉ O → b k^m ≤ a^m := by
  obtain ⟨T, hT⟩ := column_mass_translate R A
  refine compact_peak_concentration (fun k => R k x) z hz b h₀ hu O a r ha har hoff s hcov m he T (A z) ?_ ?_
  · intros
    apply column_mass_translate_orbit R A x T hT b m hA
  · intros
    apply column_mass_translate_fixed R A T hT z hf

end BMSZ.Theory.Paper.JAMS
