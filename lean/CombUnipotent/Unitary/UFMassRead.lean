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
import CombUnipotent.Unitary.UFMassOperator
import CombUnipotent.Unitary.UFReadRe
import CombUnipotent.Unitary.UFReadReal
import CombUnipotent.Unitary.UFReadInputReal
import CombUnipotent.Unitary.UFReadScalar
import CombUnipotent.Unitary.UFReadVector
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

/-- The actual scalar and vector columns give one normalized operator. -/
theorem column_mass_read [CompleteSpace V] (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (a₀ v : I → ℂ) (b : K → ℝ) (h₀ : ∀ k, 0 ≤ b k) (hu : ∀ k, b k ≤ 1) (O : Set K) (a r : ℝ) (ha : 0 ≤ a) (har : a < r) (hoff : ∀ k, k ∉ O → b k ≤ a) (s : Finset K) (hcov : ∀ k : K, ∃ h ∈ s, r < b (h⁻¹*k)) (m : ℕ) (he : 8 * (s.card : ℝ) * a^m ≤ r^m) (hb : ∀ k, matrixTest a₀ (T k⁻¹) v = ((b k ^ m : ℝ) : ℂ)) (R : K →* (PiLp 2 (fun _ : I => ℂ) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))) (hR : ∀ k x, R k x = hilbertColumnAction T (1 : K →* (ℂ ≃ₗᵢ[ℂ] ℂ)) k x) (S : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V))) (hS : ∀ k x, S k x = hilbertColumnAction T U k x)  : ∃ (c : ℝ) (N : V →L[ℝ] V), (0 < c ∧ c ≤ 1 ∧ 0 ≤ a^m ∧ 8 * a^m ≤ c ∧ ∀ k, k ∉ O → b k^m ≤ a^m) ∧ (∀ w, ∃ y, (∀ k, S k y = y) ∧ hilbertRead v y = N w) ∧ ∀ w, compactMean (fun k => b k ^ m) (fun k => U k w) c (N w) := by
  letI : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  obtain ⟨A, hA⟩ := hilbertRead_re v
  obtain ⟨B, hB⟩ := hilbertRead_real (V := V) v
  obtain ⟨C, hC⟩ := hilbertInput_real (V := V) a₀
  have hscalar : ∀ k, A (R k (hilbertInput a₀ (1 : ℂ))) = b k ^ m := by
    intro k
    exact hilbertRead_scalar_value T a₀ v (fun k => b k ^ m) hb R hR A hA k
  have hvector : ∀ k w, B (S k (C w)) = (b k ^ m) • U k w := by
    intro k w
    exact hilbertRead_vector_value T U a₀ v (fun k => b k ^ m) hb S hS B hB C hC k w
  obtain ⟨c, N, hc, hfix, hmean⟩ :=
    column_mass_operator R S A B C (hilbertInput a₀ (1 : ℂ)) b h₀ hu O a r ha har
      hoff s hcov m he hscalar (fun k w => U k w) hvector
  refine ⟨c, N, hc, ?_, hmean⟩
  intro w
  obtain ⟨y, hy, hBy⟩ := hfix w
  refine ⟨y, ?_, (hB y).symm.trans hBy⟩
  intro k
  exact (realFixedSpace_mem S y).mp hy k

end BMSZ.Theory.Paper.JAMS
