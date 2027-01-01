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
import CombUnipotent.Unitary.UFCommonRead
import CombUnipotent.Unitary.UFMassPeak

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Filter BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical InnerProductSpace Topology

variable {K G V W I H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The actual inverse coefficient of the peak has common finite image. -/
theorem column_common_peak_power [CompleteSpace V] (U : K →* (V ≃ₗᵢ[ℂ] V)) (r : K →* Module.End ℂ V) (hρ : ∀ k w, r k w = U k w) (hr : FiniteTypes r) [Nonempty I] (D : K →* (H ≃ₗᵢ[ℂ] H)) (d : OrthonormalBasis I ℂ H) (hc : ∀ i, Continuous (fun k : K => D k (d i))) (O : Set K) (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (hoff : ∀ k, k ∉ O → unitaryPeak D d k ≤ a) (s : Finset K) (hcov : ∀ k : K, ∃ h ∈ s, t < unitaryPeak D d (h⁻¹*k)) (m : ℕ) (he : 8 * (s.card : ℝ) * a^m ≤ t^m)  : ∃ (c : ℝ) (N : V →L[ℝ] V), 0 < c ∧ c ≤ 1 ∧ 0 ≤ a^m ∧ 8 * a^m ≤ c ∧ (∀ k, k ∉ O → unitaryPeak D d k^m ≤ a^m) ∧ (∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ ∀ w, N w ∈ E) ∧ ∀ w, compactMean (fun k => unitaryPeak D d k ^ m) (fun k => U k w) c (N w) := by
  obtain ⟨J, hJ, hδ, T, a₀, v, hT, hb⟩ := unitaryPeak_inverse_test D d hc m
  letI : Fintype J := hJ
  letI : DecidableEq J := hδ
  obtain ⟨h₀, hu⟩ := column_mass_peak_bounds D d
  exact column_common_read T U hT r hρ hr a₀ v (unitaryPeak D d) h₀ hu O a t ha hat hoff s hcov m he hb

end BMSZ.Theory.Paper.JAMS
