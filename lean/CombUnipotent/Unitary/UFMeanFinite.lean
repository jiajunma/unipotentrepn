import CombUnipotent.Analysis.ThetaCompactTypes
import CombUnipotent.Unitary.UFMeanTypes
import CombUnipotent.Unitary.UFMeanCone
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- A fixed compact test representation and the simultaneous approximation give the cone criterion. -/
theorem compact_mean_finite_types (p : V → ℝ) (hp : Continuous p) (ha : ∀ u v, p (u+v) ≤ p u + p v) (hs : ∀ (a : ℝ) (v : V), 0 ≤ a → p (a • v) = a * p v) (r : K →* Module.End ℂ V) (hr : FiniteTypes r) (τ : K →* Module.End ℂ Z) (v : Z) (j : W →ₗᵢ[ℝ] V) (L : W → ℝ) (R : ℝ) (B : W → V) (x : W → K → V) (t : K → ℝ) (c : ℝ) (ht : ∀ k, 0 ≤ t k) (hc : 0 < c) (O : Set K) (e : ℝ) (he : 0 ≤ e) (hsmall : 8*e ≤ c) (hoff : ∀ k, k ∉ O → t k ≤ e) (hm : ∀ z, L z ≤ R * ‖z‖ → compactMean t (x z) c (B z)) (hn : ∀ z, L z ≤ R * ‖z‖ → ∀ k, ‖x z k‖ ≤ ‖j z‖) (hpw : ∀ z, L z ≤ R * ‖z‖ → ∀ k, p (x z k) ≤ p (j z)) (hu : ∀ z, L z ≤ R * ‖z‖ → ∀ k ∈ O, ‖x z k - j z‖ ≤ ‖j z‖/4) (hF : ∀ z : W, ∃ A : Z →ₗ[ℂ] V, (∀ k u, A (τ k u) = r k (A u)) ∧ c • B z = A v) : compactApproxAt j p L R := by
  obtain ⟨E, hE, hB⟩ := compact_type_fixed_image r hr τ v B c hc hF
  exact compact_mean_image p hp ha hs j L R B x t c ht hc O e he hsmall hoff hm hn hpw hu E hE hB

end BMSZ.Theory.Paper.JAMS
