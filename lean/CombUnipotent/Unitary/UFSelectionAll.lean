import CombUnipotent.Unitary.UFSelectionInduct
import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One selection works for the entire finite family. -/
theorem rayleigh_joint_all [DecidableEq J] (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hp : ∀ i x, 0 ≤ b i x) (ha : ∀ i x y, b i (x + y) ≤ b i x + b i y) (hs : ∀ i (s : ℝ) (x : V), b i (s • x) = |s| * b i x) (hT : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T j i x‖ ≤ M * ‖x‖) (hB : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, b i (T j i x) ≤ K * b i x) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hc : ∀ k ∈ F, ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T k i (T j i x) - T j i (T k i x)‖ ≤ e i * ‖x‖) (hS : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x y, ⟪T j i x, y⟫_ℝ = ⟪x, T j i y⟫_ℝ) (j₀ : J) (hj₀ : j₀ ∈ F) (c : ℝ) (hw : ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ (i : ℕ) (v : V), k ≤ i ∧ ‖v‖ = 1 ∧ b i v ≤ δ ∧ c ≤ ⟪T j₀ i v, v⟫_ℝ) : ∃ a : J → ℝ, c ≤ a j₀ ∧ rayleighAttainable (rayleighFamily b T F a) := by
  have h := rayleigh_joint_induct b T F N M K hM hK hp ha hs hT hB e he hc hS j₀ hj₀ c hw F
    (Finset.Subset.refl F)
  rw [Finset.insert_eq_of_mem hj₀] at h
  exact h

end BMSZ.Theory.Paper.JAMS
