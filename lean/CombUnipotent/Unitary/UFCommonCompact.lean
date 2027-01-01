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
import CombUnipotent.Unitary.UFCommonPower
import CombUnipotent.Unitary.UFCommonEstimates
import CombUnipotent.Unitary.UFMassPeak

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Filter BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical InnerProductSpace Topology

variable {K G V W I H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every open identity neighborhood has one finite image operator for the given test. -/
theorem column_common_compact [CompleteSpace V] [CompactSpace K] (U : K →* (V ≃ₗᵢ[ℂ] V)) (r : K →* Module.End ℂ V) (hρ : ∀ k w, r k w = U k w) (hr : FiniteTypes r) [Nonempty I] (D : K →* (H ≃ₗᵢ[ℂ] H)) (d : OrthonormalBasis I ℂ H) (hD : Function.Injective D) (hc : ∀ i, Continuous (fun k : K => D k (d i))) (O : Set K) (ho : IsOpen O) (hi : 1 ∈ O) (p : V → ℝ) (hp : Continuous p) (hadd : ∀ u v, p (u+v) ≤ p u + p v) (hs : ∀ (a : ℝ) (v : V), 0 ≤ a → p (a • v) = a * p v) (hinv : ∀ k w, p (U k w) ≤ p w)  : ∃ m : ℕ, 0 < m ∧ ∃ (c : ℝ) (N : V →L[ℝ] V), 0 < c ∧ c ≤ 1 ∧ (∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ ∀ w, N w ∈ E) ∧ (∀ w, p (N w) ≤ p w) ∧ (∀ w, (∀ k ∈ O, ‖U k w - w‖ ≤ ‖w‖/4) → ‖N w - w‖ ≤ ‖w‖/2) ∧ ∀ w, compactMean (fun k => unitaryPeak D d k ^ m) (fun k => U k w) c (N w) := by
  obtain ⟨a, t, s, m, ha, hat, hu, hm, hoff, hcov, he⟩ :=
    unitaryPeak_power_cover D hD d hc O ho hi
  obtain ⟨c, N, hc₀, hc₁, hn, ht, ho₁, hE, hmean⟩ :=
    column_common_peak_power U r hρ hr D d hc O a t ha hat hoff s hcov m he
  obtain ⟨h₁, h₂⟩ :=
    column_common_estimates U (unitaryPeak D d) (column_mass_peak_bounds D d).1 O a m c
      hc₀ N hn ht ho₁ hmean p hp hadd hs hinv
  exact ⟨m, hm, c, N, hc₀, hc₁, hE, h₁, h₂, hmean⟩

end BMSZ.Theory.Paper.JAMS
