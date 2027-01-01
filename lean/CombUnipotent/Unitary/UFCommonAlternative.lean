import CombUnipotent.Analysis.ThetaCompactTypes
import CombUnipotent.Unitary.UFReadOrbit
import CombUnipotent.Unitary.UFReadAction
import CombUnipotent.Unitary.UFColumnHom
import CombUnipotent.Unitary.UFPeakPower
import CombUnipotent.Unitary.UFActionTest
import CombUnipotent.Unitary.UFHeightInvariant
import CombUnipotent.Unitary.UFMeanReal
import CombUnipotent.Unitary.UFAppliedAlternative
import CombUnipotent.Unitary.UFAppliedRadius
import CombUnipotent.Unitary.UFTestScalar
import CombUnipotent.Unitary.UFTestTriangle
import CombUnipotent.Unitary.UFCommonApprox

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Filter BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical InnerProductSpace Topology

variable {K G V W I H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The local displacement input gives the full dyadic alternative. -/
theorem column_common_test_alternative [CompleteSpace V] [CompactSpace K] (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (h : G → ℝ) (a : ℝ) (hh : ∀ g, 1 ≤ h g) (ha : 0 ≤ a) (hP : ∀ w : V, ‖P w‖ ≤ ‖w‖) (i : K →* G) (hK : ∀ g k, h (g * i k) = h g) (r : K →* Module.End ℂ V) (hρ : ∀ k w, r k w = U (i k) w) (hr : FiniteTypes r) [Nonempty I] (D : K →* (H ≃ₗᵢ[ℂ] H)) (d : OrthonormalBasis I ℂ H) (hD : Function.Injective D) (hc : ∀ i, Continuous (fun k : K => D k (d i))) (j : W →ₗᵢ[ℝ] V) (L : W → ℝ) (hn : ∀ R₀ : ℝ, 1 ≤ R₀ → ∃ O : Set K, IsOpen O ∧ 1 ∈ O ∧ ∀ w : W, L w ≤ R₀ * ‖w‖ → ∀ k ∈ O, ‖U (i k) (j w) - j w‖ ≤ ‖w‖/4) (hp : P ≠ 0) (hirr : ∀ N : Submodule ℂ V, IsClosed (N : Set V) → (∀ g : G, ∀ v : V, v ∈ N → U g v ∈ N) → N = ⊥ ∨ N = ⊤) (hL : ∀ v, 0 ≤ L v) (hLS : ∀ (b : ℝ) (v : W), 0 < b → L (b • v) = b * L v) : polynomialTest (compactTestNorm U P h a ∘ j) L ∨ ∃ c : ℕ → ℕ, (∀ n, dyadicTest (compactTestNorm U P h a ∘ j) L n (c n)) ∧ (∀ n m, dyadicTest (compactTestNorm U P h a ∘ j) L n m → c n ≤ m) ∧ ∃ (n : ℕ → ℕ) (w : ℕ → W), (∀ i, i ≤ n i) ∧ Tendsto (fun i => ((2 : ℝ)^(n i))⁻¹) atTop (𝓝 0) ∧ (∀ i, ‖w i‖ = 1 ∧ ((2 : ℝ)^(n i))⁻¹ * L (w i) ≤ 2 ∧ (2 : ℝ)^(c (n i)) * (compactTestNorm U P h a ∘ j) (w i) < ((2 : ℝ)^i)⁻¹) ∧ (∀ (i : ℕ) (v : W), ‖v‖ ≤ (2 : ℝ)^(c (n i)) * (compactTestNorm U P h a ∘ j) v + ((2 : ℝ)^(n i))⁻¹ * L v) := by
  have hB := column_common_approximation U P h a hh ha hP i hK r hρ hr D d hD hc j L hn
  exact compactTestNorm_dyadic U P h a hh ha hP hp hirr j L hB hL hLS

end BMSZ.Theory.Paper.JAMS
