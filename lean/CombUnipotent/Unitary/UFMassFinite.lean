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
import CombUnipotent.Unitary.UFMassRead
import CombUnipotent.Unitary.UFReadAction
import CombUnipotent.Unitary.UFReadOutputs
import CombUnipotent.Unitary.UFReadModel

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

/-- All normalized outputs have finite orbit witnesses in the same matrix model. -/
theorem column_mass_finite [CompleteSpace V] (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (hT : unitaryMatrixAction T) (a₀ v : I → ℂ) (b : K → ℝ) (h₀ : ∀ k, 0 ≤ b k) (hu : ∀ k, b k ≤ 1) (O : Set K) (a r : ℝ) (ha : 0 ≤ a) (har : a < r) (hoff : ∀ k, k ∉ O → b k ≤ a) (s : Finset K) (hcov : ∀ k : K, ∃ h ∈ s, r < b (h⁻¹*k)) (m : ℕ) (he : 8 * (s.card : ℝ) * a^m ≤ r^m) (hb : ∀ k, matrixTest a₀ (T k⁻¹) v = ((b k ^ m : ℝ) : ℂ))  : ∃ (c : ℝ) (N : V →L[ℝ] V), (0 < c ∧ c ≤ 1 ∧ 0 ≤ a^m ∧ 8 * a^m ≤ c ∧ ∀ k, k ∉ O → b k^m ≤ a^m) ∧ (∀ w, ∃ y : PiLp 2 (fun _ : I => V), hilbertRead v y = N w ∧ ∀ k, U k (N w) = hilbertRead (T k *ᵥ v) y ∧ U k (N w) ∈ Submodule.span ℂ (Set.range fun i : I => y i)) ∧ ∀ w, compactMean (fun k => b k ^ m) (fun k => U k w) c (N w) := by
  letI : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  obtain ⟨R, hR⟩ := hilbertRead_action T (1 : K →* (ℂ ≃ₗᵢ[ℂ] ℂ)) hT
  obtain ⟨S, hS⟩ := hilbertRead_action T U hT
  obtain ⟨c, N, hc, hfix, hmean⟩ :=
    column_mass_read T U a₀ v b h₀ hu O a r ha har hoff s hcov m he hb R hR S hS
  refine ⟨c, N, hc, ?_, hmean⟩
  exact hilbertRead_finite_outputs T U v S hS N hfix

end BMSZ.Theory.Paper.JAMS
