import CombUnipotent.Unitary.UFThresholdFirst
import CombUnipotent.Unitary.UFSelectionEmpty
import CombUnipotent.Unitary.UFSelectionWeaken
import CombUnipotent.Unitary.UFSelectionStable
import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The threshold for the first operator respects the prescribed lower witness. -/
theorem rayleigh_joint_begin (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hp : ∀ i x, 0 ≤ b i x) (ha : ∀ i x y, b i (x + y) ≤ b i x + b i y) (hs : ∀ i (s : ℝ) (x : V), b i (s • x) = |s| * b i x) (hT : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T j i x‖ ≤ M * ‖x‖) (hB : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, b i (T j i x) ≤ K * b i x) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hc : ∀ k ∈ F, ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T k i (T j i x) - T j i (T k i x)‖ ≤ e i * ‖x‖) (hS : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x y, ⟪T j i x, y⟫_ℝ = ⟪x, T j i y⟫_ℝ) (j₀ : J) (hj₀ : j₀ ∈ F) (c : ℝ) (hw : ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ (i : ℕ) (v : V), k ≤ i ∧ ‖v‖ = 1 ∧ b i v ≤ δ ∧ c ≤ ⟪T j₀ i v, v⟫_ℝ) : ∃ β : ℝ, c ≤ β ∧ rayleighAttainable (fun i v δ => (rayleighFamily b T ∅ (fun _ => 0)) i v δ ∧ ‖T j₀ i v - β • v‖ ≤ δ) := by
  refine rayleigh_threshold_first (T j₀)
    (rayleighFamily b T ∅ (fun _ => 0)) N M (hT j₀ hj₀) hM
    (rayleigh_joint_empty b T j₀ c hw)
    (rayleigh_joint_weaken b T ∅ (fun _ => 0))
    (hS j₀ hj₀) ?_ c ?_
  · intro t ht htM
    exact rayleigh_joint_stable b T F N M K hM hK hp ha hs hT hB e he hc
      ∅ (Finset.empty_subset F) (fun _ => 0) j₀ hj₀ _ t ht htM
  · intro k δ hδ
    obtain ⟨i, v, hki, hv, hb, hcv⟩ := hw k δ hδ
    refine ⟨i, v, hki, hv, ?_, hcv⟩
    exact ⟨hb, by intro j hj; simp at hj⟩

end BMSZ.Theory.Paper.JAMS
