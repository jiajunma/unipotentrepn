import CombUnipotent.Unitary.UFSelectionKeep
import CombUnipotent.Unitary.UFSelectionOld
import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One tail condition suffices simultaneously for all old labels. -/
theorem rayleigh_joint_vector (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hp : ∀ i x, 0 ≤ b i x) (ha : ∀ i x y, b i (x + y) ≤ b i x + b i y) (hs : ∀ i (s : ℝ) (x : V), b i (s • x) = |s| * b i x) (hT : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T j i x‖ ≤ M * ‖x‖) (hB : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, b i (T j i x) ≤ K * b i x) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hc : ∀ k ∈ F, ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T k i (T j i x) - T j i (T k i x)‖ ≤ e i * ‖x‖) (E : Finset J) (hE : E ⊆ F) (a : J → ℝ) (j : J) (hj : j ∈ F) (β t : ℝ) (ht : 0 < t) (htM : t * (M + |β|) ≤ 1 / 2) (τ δ : ℝ) (hτ : 0 < τ) (h1 : 2 * (1 + t * (K + |β|)) * τ ≤ δ) (h2 : 2 * (1 + t * (M + |β|) + t) * τ ≤ δ) (i : ℕ) (hi : N ≤ i) (hiτ : e i ≤ τ) (v : V) (hv : ‖v‖ = 1) (hr : (rayleighFamily b T E a) i v τ) : (rayleighFamily b T E a) i (rayleighUnit (rayleighStep (rayleighShift (T j i) β) t v)) δ := by
  constructor
  · exact rayleigh_joint_keep (T j i) M hM (hT j hj i hi) β t ht htM v hv (b i) (hp i) (ha i) (hs i) K hK (hB j hj i hi) τ δ hr.1 h1
  · intro k hk
    refine rayleigh_joint_old (T j i) M hM (hT j hj i hi) β t ht htM v hv (T k i) (a k) τ δ (hr.2 k hk) ?_ h2
    refine (hc k (hE hk) j hj i hi v).trans ?_
    rw [hv, mul_one]
    exact hiτ

end BMSZ.Theory.Paper.JAMS
