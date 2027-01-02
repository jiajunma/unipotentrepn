import CombUnipotent.Unitary.UFSelectionSmall
import CombUnipotent.Unitary.UFSelectionModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An eventual expectation bound on the given units supplies initial witnesses. -/
theorem rayleigh_joint_witness (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (j₀ : J) (c : ℝ) (w : ℕ → V) (hwn : ∀ i, ‖w i‖ = 1) (hwb : Tendsto (fun i => b i (w i)) atTop (𝓝 0)) (hpos : ∃ m, ∀ i, m ≤ i → c ≤ ⟪T j₀ i (w i), w i⟫_ℝ) : ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ (i : ℕ) (v : V), k ≤ i ∧ ‖v‖ = 1 ∧ b i v ≤ δ ∧ c ≤ ⟪T j₀ i v, v⟫_ℝ := by
  intro k δ hδ
  obtain ⟨m, hm⟩ := hpos
  obtain ⟨n, hn⟩ := rayleigh_joint_small (fun i => b i (w i)) hwb δ hδ
  refine ⟨max k (max m n), w (max k (max m n)), le_max_left k (max m n), hwn _, ?_, ?_⟩
  · exact hn _ (le_trans (le_max_right m n) (le_max_right k (max m n)))
  · exact hm _ (le_trans (le_max_left m n) (le_max_right k (max m n)))

end BMSZ.Theory.Paper.JAMS
