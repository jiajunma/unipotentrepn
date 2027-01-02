import CombUnipotent.Unitary.UFSelectionExtend
import CombUnipotent.Unitary.UFSelectionUpdate
import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Insertion preserves the first selected value and allows repeated labels. -/
theorem rayleigh_joint_preserve [DecidableEq J] (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hp : ∀ i x, 0 ≤ b i x) (ha : ∀ i x y, b i (x + y) ≤ b i x + b i y) (hs : ∀ i (s : ℝ) (x : V), b i (s • x) = |s| * b i x) (hT : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T j i x‖ ≤ M * ‖x‖) (hB : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, b i (T j i x) ≤ K * b i x) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hc : ∀ k ∈ F, ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T k i (T j i x) - T j i (T k i x)‖ ≤ e i * ‖x‖) (hS : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x y, ⟪T j i x, y⟫_ℝ = ⟪x, T j i y⟫_ℝ) (E : Finset J) (hE : E ⊆ F) (a : J → ℝ) (hr : rayleighAttainable (rayleighFamily b T E a)) (j : J) (hj : j ∈ F) (j₀ : J) (c : ℝ) (hc₀ : c ≤ a j₀) (h₀ : j₀ ∈ E) : ∃ d : J → ℝ, c ≤ d j₀ ∧ rayleighAttainable (rayleighFamily b T (insert j E) d) := by
  by_cases hjE : j ∈ E
  · refine ⟨a, hc₀, ?_⟩
    rwa [Finset.insert_eq_of_mem hjE]
  · obtain ⟨β, hβ⟩ := rayleigh_joint_extend b T F N M K hM hK hp ha hs hT hB e he hc hS E hE a hr j hj
    refine ⟨Function.update a j β, ?_, rayleigh_joint_update b T E a j hjE β hβ⟩
    have hne : j₀ ≠ j := by
      intro h
      apply hjE
      simpa only [h] using h₀
    rw [Function.update_of_ne hne]
    exact hc₀

end BMSZ.Theory.Paper.JAMS
