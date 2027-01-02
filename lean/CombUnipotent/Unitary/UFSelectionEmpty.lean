import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An initial witness meets the empty set of residual conditions. -/
theorem rayleigh_joint_empty (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (j₀ : J) (c : ℝ) (hw : ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ (i : ℕ) (v : V), k ≤ i ∧ ‖v‖ = 1 ∧ b i v ≤ δ ∧ c ≤ ⟪T j₀ i v, v⟫_ℝ) : rayleighAttainable (rayleighFamily b T ∅ (fun _ => 0)) := by
  intro k δ hδ
  obtain ⟨i, v, hi, hv, hbi, _⟩ := hw k δ hδ
  refine ⟨i, v, hi, hv, hbi, ?_⟩
  intro l hl
  exact (Finset.notMem_empty l hl).elim

end BMSZ.Theory.Paper.JAMS
