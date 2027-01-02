import CombUnipotent.Unitary.UFSelectionBegin
import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The singleton set retains the first lower bound. -/
theorem rayleigh_joint_first (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hp : ∀ i x, 0 ≤ b i x) (ha : ∀ i x y, b i (x + y) ≤ b i x + b i y) (hs : ∀ i (s : ℝ) (x : V), b i (s • x) = |s| * b i x) (hT : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T j i x‖ ≤ M * ‖x‖) (hB : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, b i (T j i x) ≤ K * b i x) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hc : ∀ k ∈ F, ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T k i (T j i x) - T j i (T k i x)‖ ≤ e i * ‖x‖) (hS : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x y, ⟪T j i x, y⟫_ℝ = ⟪x, T j i y⟫_ℝ) (j₀ : J) (hj₀ : j₀ ∈ F) (c : ℝ) (hw : ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ (i : ℕ) (v : V), k ≤ i ∧ ‖v‖ = 1 ∧ b i v ≤ δ ∧ c ≤ ⟪T j₀ i v, v⟫_ℝ) : ∃ β : ℝ, c ≤ β ∧ rayleighAttainable (rayleighFamily b T {j₀} (fun _ => β)) := by
  obtain ⟨β, hβ, hr⟩ := rayleigh_joint_begin b T F N M K hM hK hp ha hs hT hB e he hc hS j₀ hj₀ c hw
  refine ⟨β, hβ, ?_⟩
  intro k δ hδ
  obtain ⟨i, v, hki, hv, hmem, hj⟩ := hr k δ hδ
  obtain ⟨hb, -⟩ := hmem
  refine ⟨i, v, hki, hv, hb, ?_⟩
  intro m hm
  rw [Finset.mem_singleton] at hm
  subst hm
  exact hj

end BMSZ.Theory.Paper.JAMS
