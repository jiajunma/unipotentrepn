import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Changing a new coordinate preserves all old values. -/
theorem rayleigh_joint_update [DecidableEq J] (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (E : Finset J) (a : J → ℝ) (j : J) (hj : j ∉ E) (β : ℝ) (hr : rayleighAttainable (fun i v δ => (rayleighFamily b T E a) i v δ ∧ ‖T j i v - β • v‖ ≤ δ)) : rayleighAttainable (rayleighFamily b T (insert j E) (Function.update a j β)) := by
  intro k δ hδ
  obtain ⟨i, v, hk, hv, hold, hnew⟩ := hr k δ hδ
  refine ⟨i, v, hk, hv, ?_⟩
  refine ⟨hold.1, ?_⟩
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl | hlE
  · rw [Function.update_self]
    exact hnew
  · have hlj : l ≠ j := by
      intro h
      apply hj
      rw [← h]
      exact hlE
    rw [Function.update_of_ne hlj]
    exact hold.2 l hlE

end BMSZ.Theory.Paper.JAMS
