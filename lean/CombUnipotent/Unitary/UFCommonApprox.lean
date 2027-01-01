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
import CombUnipotent.Unitary.UFCommonLocal

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Filter BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical InnerProductSpace Topology

variable {K G V W I H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The weighted observation admits finite approximation on each cone. -/
theorem column_common_approximation [CompleteSpace V] [CompactSpace K] (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (h : G → ℝ) (a : ℝ) (hh : ∀ g, 1 ≤ h g) (ha : 0 ≤ a) (hP : ∀ w : V, ‖P w‖ ≤ ‖w‖) (i : K →* G) (hK : ∀ g k, h (g * i k) = h g) (r : K →* Module.End ℂ V) (hρ : ∀ k w, r k w = U (i k) w) (hr : FiniteTypes r) [Nonempty I] (D : K →* (H ≃ₗᵢ[ℂ] H)) (d : OrthonormalBasis I ℂ H) (hD : Function.Injective D) (hc : ∀ i, Continuous (fun k : K => D k (d i))) (j : W →ₗᵢ[ℝ] V) (L : W → ℝ) (hn : ∀ R₀ : ℝ, 1 ≤ R₀ → ∃ O : Set K, IsOpen O ∧ 1 ∈ O ∧ ∀ w : W, L w ≤ R₀ * ‖w‖ → ∀ k ∈ O, ‖U (i k) (j w) - j w‖ ≤ ‖w‖/4) : ∀ R₀ : ℝ, 1 ≤ R₀ → compactApproxAt j (compactTestNorm U P h a) L R₀ := by
  intro R₀ h₀
  obtain ⟨O, ho, hi, hdist⟩ := hn R₀ h₀
  refine column_common_local (U.comp i) r hρ hr D d hD hc
    (compactTestNorm U P h a)
    (compactTestNorm_continuous U P h a hh ha hP)
    (compactTestNorm_add_le U P h a hh ha hP) ?_
    (fun k w => (compactTestNorm_right_invariant U P h a hh ha hP i hK w k).le)
    j L R₀ O ho hi hdist
  intro b w hb
  simpa [abs_of_nonneg hb] using
    (compactTestNorm_smul U P h a (b : ℂ) w)

end BMSZ.Theory.Paper.JAMS
