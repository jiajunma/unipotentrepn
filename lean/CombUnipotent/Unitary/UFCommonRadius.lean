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

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Filter BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical InnerProductSpace Topology

variable {K G V W I H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A single finite complex range suffices on the full real radius cone. -/
theorem column_common_radius [CompleteSpace V] (U : K →* (V ≃ₗᵢ[ℂ] V)) (j : W →ₗᵢ[ℝ] V) (L : W → ℝ) (R₀ : ℝ) (O : Set K) (p : V → ℝ) (N : V →L[ℝ] V) (hE : ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ ∀ w, N w ∈ E) (ht : (∀ w, p (N w) ≤ p w)) (he : (∀ w, (∀ k ∈ O, ‖U k w - w‖ ≤ ‖w‖/4) → ‖N w - w‖ ≤ ‖w‖/2)) (hn : ∀ w : W, L w ≤ R₀ * ‖w‖ → ∀ k ∈ O, ‖U k (j w) - j w‖ ≤ ‖w‖/4) : compactApproxAt j p L R₀ := by
  rcases hE with ⟨E, hE₀, hmem⟩
  refine ⟨E.restrictScalars ℝ, compact_type_real E hE₀, fun w => N (j w), ?_⟩
  intro w hw
  refine ⟨hmem (j w), ?_, ht (j w)⟩
  have hclose : ∀ k ∈ O, ‖U k (j w) - j w‖ ≤ ‖j w‖ / 4 := by
    intro k hk
    rw [j.norm_map]
    exact hn w hw k hk
  have h := he (j w) hclose
  rwa [j.norm_map] at h

end BMSZ.Theory.Paper.JAMS
