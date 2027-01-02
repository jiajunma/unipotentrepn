import CombUnipotent.Unitary.UFSelectionTolerance
import CombUnipotent.Unitary.UFSelectionSmall
import CombUnipotent.Unitary.UFSelectionVector
import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The normalized centered perturbation preserves all old errors at every tolerance. -/
theorem rayleigh_joint_stable (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hp : ∀ i x, 0 ≤ b i x) (ha : ∀ i x y, b i (x + y) ≤ b i x + b i y) (hs : ∀ i (s : ℝ) (x : V), b i (s • x) = |s| * b i x) (hT : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T j i x‖ ≤ M * ‖x‖) (hB : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, b i (T j i x) ≤ K * b i x) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hc : ∀ k ∈ F, ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T k i (T j i x) - T j i (T k i x)‖ ≤ e i * ‖x‖) (E : Finset J) (hE : E ⊆ F) (a : J → ℝ) (j : J) (hj : j ∈ F) (β t : ℝ) (ht : 0 < t) (htM : t * (M + |β|) ≤ 1 / 2) (δ : ℝ) (hδ : 0 < δ) : ∃ (m : ℕ) (τ : ℝ), 0 < τ ∧ ∀ i, m ≤ i → ∀ v, ‖v‖ = 1 → (rayleighFamily b T E a) i v τ → (rayleighFamily b T E a) i (rayleighUnit (rayleighStep (rayleighShift (T j i) β) t v)) δ := by
  obtain ⟨τ, hτ, h1, h2⟩ :=
    rayleigh_joint_tolerance (M + |β|) (K + |β|) t
      (add_nonneg hM (abs_nonneg β)) (add_nonneg hK (abs_nonneg β)) ht δ hδ
  obtain ⟨m, hm⟩ := rayleigh_joint_small e he τ hτ
  refine ⟨max N m, τ, hτ, ?_⟩
  intro i hi v hv hr
  exact rayleigh_joint_vector b T F N M K hM hK hp ha hs hT hB e he hc E hE a j hj β t ht htM
    τ δ hτ h1 h2 i (le_trans (le_max_left N m) hi)
    (hm i (le_trans (le_max_right N m) hi)) v hv hr

end BMSZ.Theory.Paper.JAMS
