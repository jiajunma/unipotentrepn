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

/-- The observed fixed radius estimate follows from local displacement and finite types. -/
theorem column_common_test_bound [CompleteSpace V] [CompactSpace K] (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (h : G → ℝ) (a : ℝ) (hh : ∀ g, 1 ≤ h g) (ha : 0 ≤ a) (hP : ∀ w : V, ‖P w‖ ≤ ‖w‖) (i : K →* G) (hK : ∀ g k, h (g * i k) = h g) (r : K →* Module.End ℂ V) (hρ : ∀ k w, r k w = U (i k) w) (hr : FiniteTypes r) [Nonempty I] (D : K →* (H ≃ₗᵢ[ℂ] H)) (d : OrthonormalBasis I ℂ H) (hD : Function.Injective D) (hc : ∀ i, Continuous (fun k : K => D k (d i))) (j : W →ₗᵢ[ℝ] V) (L : W → ℝ) (hn : ∀ R₀ : ℝ, 1 ≤ R₀ → ∃ O : Set K, IsOpen O ∧ 1 ∈ O ∧ ∀ w : W, L w ≤ R₀ * ‖w‖ → ∀ k ∈ O, ‖U (i k) (j w) - j w‖ ≤ ‖w‖/4) (hp : P ≠ 0) (hirr : ∀ N : Submodule ℂ V, IsClosed (N : Set V) → (∀ g : G, ∀ v : V, v ∈ N → U g v ∈ N) → N = ⊥ ∨ N = ⊤)  : ∀ R₀ : ℝ, 1 ≤ R₀ → ∃ B : ℝ, ∀ w : W, L w ≤ R₀ * ‖w‖ → ‖w‖ ≤ B * (compactTestNorm U P h a ∘ j) w := by
  apply compactTestNorm_radius U P h a hh ha hP hp hirr j L
  exact column_common_approximation U P h a hh ha hP i hK r hρ hr D d hD hc j L hn

end BMSZ.Theory.Paper.JAMS
