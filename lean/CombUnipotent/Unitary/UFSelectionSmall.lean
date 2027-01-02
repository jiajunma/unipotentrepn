import CombUnipotent.Unitary.UFSelectionModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The commutator bound is small on a tail. -/
theorem rayleigh_joint_small (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ) : ∃ m : ℕ, ∀ i, m ≤ i → e i ≤ δ := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((tendsto_order.mp he).2 δ hδ)
  exact ⟨m, fun i hi => (hm i hi).le⟩

end BMSZ.Theory.Paper.JAMS
