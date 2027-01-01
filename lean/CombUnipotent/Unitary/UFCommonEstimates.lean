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
import CombUnipotent.Unitary.UFMassTest
import CombUnipotent.Unitary.UFMassError

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Filter BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical InnerProductSpace Topology

variable {K G V W I H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The same operator contracts the test and satisfies the local half estimate. -/
theorem column_common_estimates
    (U : K →* (V ≃ₗᵢ[ℂ] V)) (b : K → ℝ) (h₀ : ∀ k, 0 ≤ b k) (O : Set K) (a : ℝ) (m : ℕ) (c : ℝ) (hc : 0 < c) (N : V →L[ℝ] V) (ha : 0 ≤ a^m) (ht : 8 * a^m ≤ c) (hoff : ∀ k, k ∉ O → b k^m ≤ a^m) (hm : ∀ w, compactMean (fun k => b k ^ m) (fun k => U k w) c (N w)) (p : V → ℝ) (hp : Continuous p) (hadd : ∀ u v, p (u+v) ≤ p u + p v) (hs : ∀ (a : ℝ) (v : V), 0 ≤ a → p (a • v) = a * p v) (hinv : ∀ k w, p (U k w) ≤ p w) :
    (∀ w, p (N w) ≤ p w) ∧ (∀ w, (∀ k ∈ O, ‖U k w - w‖ ≤ ‖w‖/4) → ‖N w - w‖ ≤ ‖w‖/2) := by
  constructor
  · intro w
    exact column_mass_test U b h₀ m c hc N w (hm w) p hp hadd hs (fun k => hinv k w)
  · intro w hw
    exact column_mass_error U b h₀ m c hc N w (hm w) O a ha ht hoff hw

end BMSZ.Theory.Paper.JAMS
