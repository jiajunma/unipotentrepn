import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The empty expectation on a unit vector is one. -/
theorem frequency_word_empty (B : ι → V →ₗ[ℂ] V) (v : V) (hv : ‖v‖ = 1) : ⟪v, frequencyWord B [] v⟫_ℂ = 1 := by
  change ⟪v, v⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K, hv]
  simp

end BMSZ.Theory.Paper.JAMS
