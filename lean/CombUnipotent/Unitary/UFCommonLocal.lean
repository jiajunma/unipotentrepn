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
import CombUnipotent.Unitary.UFCommonCompact
import CombUnipotent.Unitary.UFCommonRadius

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Filter BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical InnerProductSpace Topology

variable {K G V W I H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A local displacement estimate implies the approximation for every admissible test. -/
theorem column_common_local [CompleteSpace V] [CompactSpace K] (U : K →* (V ≃ₗᵢ[ℂ] V)) (r : K →* Module.End ℂ V) (hρ : ∀ k w, r k w = U k w) (hr : FiniteTypes r) [Nonempty I] (D : K →* (H ≃ₗᵢ[ℂ] H)) (d : OrthonormalBasis I ℂ H) (hD : Function.Injective D) (hc : ∀ i, Continuous (fun k : K => D k (d i))) (p : V → ℝ) (hp : Continuous p) (hadd : ∀ u v, p (u+v) ≤ p u + p v) (hs : ∀ (a : ℝ) (v : V), 0 ≤ a → p (a • v) = a * p v) (hinv : ∀ k w, p (U k w) ≤ p w) (j : W →ₗᵢ[ℝ] V) (L : W → ℝ) (R₀ : ℝ) (O : Set K) (ho : IsOpen O) (hi : 1 ∈ O) (hn : ∀ w : W, L w ≤ R₀ * ‖w‖ → ∀ k ∈ O, ‖U k (j w) - j w‖ ≤ ‖w‖/4) : compactApproxAt j p L R₀ := by
  obtain ⟨m, hm, c, hN, hpos, hle, hE, ht, he, hmean⟩ :=
    column_common_compact U r hρ hr D d hD hc O ho hi p hp hadd hs hinv
  exact column_common_radius U j L R₀ O p hN hE ht he hn

end BMSZ.Theory.Paper.JAMS
