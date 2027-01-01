import CombUnipotent.Unitary.UFMeanError
import CombUnipotent.Unitary.UFMeanTest
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- One finite image and the simultaneous bounds imply the fixed-radius premise. -/
theorem compact_mean_image (p : V → ℝ) (hp : Continuous p) (ha : ∀ u v, p (u+v) ≤ p u + p v) (hs : ∀ (a : ℝ) (v : V), 0 ≤ a → p (a • v) = a * p v) (j : W →ₗᵢ[ℝ] V) (L : W → ℝ) (R : ℝ) (B : W → V) (x : W → K → V) (t : K → ℝ) (c : ℝ) (ht : ∀ k, 0 ≤ t k) (hc : 0 < c) (O : Set K) (e : ℝ) (he : 0 ≤ e) (hsmall : 8*e ≤ c) (hoff : ∀ k, k ∉ O → t k ≤ e) (hm : ∀ z, L z ≤ R * ‖z‖ → compactMean t (x z) c (B z)) (hn : ∀ z, L z ≤ R * ‖z‖ → ∀ k, ‖x z k‖ ≤ ‖j z‖) (hpw : ∀ z, L z ≤ R * ‖z‖ → ∀ k, p (x z k) ≤ p (j z)) (hu : ∀ z, L z ≤ R * ‖z‖ → ∀ k ∈ O, ‖x z k - j z‖ ≤ ‖j z‖/4) (E : Submodule ℝ V) (hE : FiniteDimensional ℝ E) (hi : ∀ z, B z ∈ E) : compactApproxAt j p L R := by
  refine ⟨E, hE, B, ?_⟩
  intro z hz
  have hmz : compactMean t (x z) c (B z) := hm z hz
  have hmem : B z ∈ E := hi z
  have herr := compact_mean_error (j z) t (x z) c (B z) ht hc hmz O e he hsmall hoff (hn z hz) (hu z hz)
  have htest : p (B z) ≤ p (j z) := compact_mean_test p hp ha hs (j z) t (x z) c (B z) ht hc hmz (hpw z hz)
  refine ⟨hmem, ?_, htest⟩
  rw [j.norm_map z] at herr
  exact herr

end BMSZ.Theory.Paper.JAMS
