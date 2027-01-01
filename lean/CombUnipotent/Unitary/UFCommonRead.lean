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
import CombUnipotent.Unitary.UFCommonImage
import CombUnipotent.Unitary.UFMassRead

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Filter BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical InnerProductSpace Topology

variable {K G V W I H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A normalized coefficient has a single finite image with uniform mass and tail. -/
theorem column_common_read [CompleteSpace V] (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (hT : unitaryMatrixAction T) (r : K →* Module.End ℂ V) (hρ : ∀ k w, r k w = U k w) (hr : FiniteTypes r) (a₀ v : I → ℂ) (b : K → ℝ) (h₀ : ∀ k, 0 ≤ b k) (hu : ∀ k, b k ≤ 1) (O : Set K) (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (hoff : ∀ k, k ∉ O → b k ≤ a) (s : Finset K) (hcov : ∀ k : K, ∃ h ∈ s, t < b (h⁻¹*k)) (m : ℕ) (he : 8 * (s.card : ℝ) * a^m ≤ t^m) (hb : ∀ k, matrixTest a₀ (T k⁻¹) v = ((b k ^ m : ℝ) : ℂ))  : ∃ (c : ℝ) (N : V →L[ℝ] V), 0 < c ∧ c ≤ 1 ∧ 0 ≤ a^m ∧ 8 * a^m ≤ c ∧ (∀ k, k ∉ O → b k^m ≤ a^m) ∧ (∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ ∀ w, N w ∈ E) ∧ ∀ w, compactMean (fun k => b k ^ m) (fun k => U k w) c (N w) := by
  obtain ⟨R, hR⟩ := hilbertRead_action T (1 : K →* (ℂ ≃ₗᵢ[ℂ] ℂ)) hT
  obtain ⟨S, hS⟩ := hilbertRead_action T U hT
  obtain ⟨c, N, ⟨hc, hle, hn, ht, ho⟩, hf, hm⟩ :=
    column_mass_read T U a₀ v b h₀ hu O a t ha hat hoff s hcov m he hb R hR S hS
  obtain ⟨E, hE, hNE⟩ := column_common_range T U hT r hρ hr S hS v N hf
  exact ⟨c, N, hc, hle, hn, ht, ho, ⟨E, hE, hNE⟩, hm⟩

end BMSZ.Theory.Paper.JAMS
