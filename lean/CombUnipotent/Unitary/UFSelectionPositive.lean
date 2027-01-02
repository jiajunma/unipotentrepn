import CombUnipotent.Unitary.UFSelectionAll
import CombUnipotent.Unitary.UFSelectionWitness
import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Positive first expectation gives a simultaneous approximate eigenvalue list. -/
theorem rayleigh_joint_positive [DecidableEq J] (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hp : ∀ i x, 0 ≤ b i x) (ha : ∀ i x y, b i (x + y) ≤ b i x + b i y) (hs : ∀ i (s : ℝ) (x : V), b i (s • x) = |s| * b i x) (hT : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T j i x‖ ≤ M * ‖x‖) (hB : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, b i (T j i x) ≤ K * b i x) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hc : ∀ k ∈ F, ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T k i (T j i x) - T j i (T k i x)‖ ≤ e i * ‖x‖) (hS : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x y, ⟪T j i x, y⟫_ℝ = ⟪x, T j i y⟫_ℝ) (j₀ : J) (hj₀ : j₀ ∈ F) (c : ℝ) (w : ℕ → V) (hwn : ∀ i, ‖w i‖ = 1) (hwb : Tendsto (fun i => b i (w i)) atTop (𝓝 0)) (hpos : ∃ m, ∀ i, m ≤ i → c ≤ ⟪T j₀ i (w i), w i⟫_ℝ) : ∃ a : J → ℝ, c ≤ a j₀ ∧ rayleighAttainable (rayleighFamily b T F a) := by
  exact rayleigh_joint_all b T F N M K hM hK hp ha hs hT hB e he hc hS j₀ hj₀ c
    (rayleigh_joint_witness b T j₀ c w hwn hwb hpos)

end BMSZ.Theory.Paper.JAMS
