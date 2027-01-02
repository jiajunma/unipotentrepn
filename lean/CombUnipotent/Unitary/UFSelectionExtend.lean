import CombUnipotent.Unitary.UFThresholdSelectTime
import CombUnipotent.Unitary.UFSelectionWeaken
import CombUnipotent.Unitary.UFSelectionStable
import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An attainable list extends to one prescribed operator. -/
theorem rayleigh_joint_extend (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hp : ∀ i x, 0 ≤ b i x) (ha : ∀ i x y, b i (x + y) ≤ b i x + b i y) (hs : ∀ i (s : ℝ) (x : V), b i (s • x) = |s| * b i x) (hT : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T j i x‖ ≤ M * ‖x‖) (hB : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, b i (T j i x) ≤ K * b i x) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hc : ∀ k ∈ F, ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T k i (T j i x) - T j i (T k i x)‖ ≤ e i * ‖x‖) (hS : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x y, ⟪T j i x, y⟫_ℝ = ⟪x, T j i y⟫_ℝ) (E : Finset J) (hE : E ⊆ F) (a : J → ℝ) (hr : rayleighAttainable (rayleighFamily b T E a)) (j : J) (hj : j ∈ F) : ∃ β : ℝ, rayleighAttainable (fun i v δ => (rayleighFamily b T E a) i v δ ∧ ‖T j i v - β • v‖ ≤ δ) := by
  refine ⟨sInf (rayleighBounds (T j) (rayleighFamily b T E a)), ?_⟩
  refine rayleigh_threshold_stable (T j) (rayleighFamily b T E a) N M (hT j hj) hM hr (rayleigh_joint_weaken b T E a) (hS j hj) ?_
  intro t ht htM
  exact rayleigh_joint_stable b T F N M K hM hK hp ha hs hT hB e he hc E hE a j hj _ t ht htM

end BMSZ.Theory.Paper.JAMS
