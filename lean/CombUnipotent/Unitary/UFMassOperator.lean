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
import CombUnipotent.Unitary.UFMassTogether
import CombUnipotent.Unitary.UFMassBound
import CombUnipotent.Unitary.UFMassWitness
import CombUnipotent.Unitary.UFMassMean
import CombUnipotent.Unitary.UFMassReplace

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

/-- One normalized operator works for all inputs and all fixed witnesses. -/
theorem column_mass_operator [CompleteSpace E] [CompleteSpace F] (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (A : E →L[ℝ] ℝ) (B : F →L[ℝ] W) (C : W →L[ℝ] F) (x : E) (b : K → ℝ) (h₀ : ∀ k, 0 ≤ b k) (hu : ∀ k, b k ≤ 1) (O : Set K) (a r : ℝ) (ha : 0 ≤ a) (har : a < r) (hoff : ∀ k, k ∉ O → b k ≤ a) (s : Finset K) (hcov : ∀ k : K, ∃ h ∈ s, r < b (h⁻¹*k)) (m : ℕ) (he : 8 * (s.card : ℝ) * a^m ≤ r^m) (hA : ∀ k, A (R k x) = b k ^ m) (Y : K → W → W) (hB : ∀ k w, B (S k (C w)) = (b k ^ m) • Y k w)  : ∃ (c : ℝ) (N : W →L[ℝ] W), (0 < c ∧ c ≤ 1 ∧ 0 ≤ a^m ∧ 8 * a^m ≤ c ∧ ∀ k, k ∉ O → b k^m ≤ a^m) ∧ (∀ w, ∃ y ∈ realFixedSpace S, B y = N w) ∧ ∀ w, compactMean (fun k => b k ^ m) (fun k => Y k w) c (N w) := by
  obtain ⟨z, L, hz, hf, hw, hj⟩ := column_mass_joint R S A B C x
  have h := column_mass_bound R A x z hz hf b h₀ hu O a r ha har hoff s hcov m he hA
  refine ⟨A z, (A z)⁻¹ • L, h, column_mass_scale_fixed S B L hw (A z), ?_⟩
  intro w
  exact column_mass_mean (A z) h.1 L (fun k => b k ^ m) Y w
    (column_mass_values R S A B C x z L b m hA Y hB w (hj w))

end BMSZ.Theory.Paper.JAMS
