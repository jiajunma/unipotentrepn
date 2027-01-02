import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- An operator scalar identity gives its expectation at a unit vector. -/
theorem frequency_word_value (B : ι → V →ₗ[ℂ] V) (x : V) (hx : ‖x‖ = 1) (F : Finset τ) (w : τ → List ι) (c : τ → ℂ) (b : ℂ) (hid : (∑ t ∈ F, c t • frequencyWord (B) (w t) (x)) = b • (x)) : (∑ t ∈ F, c t * ⟪x, frequencyWord (B) (w t) (x)⟫_ℂ) = b := by
  have h := congrArg (fun y : V => ⟪x, y⟫_ℂ) hid
  simp only [inner_sum, inner_smul_right] at h
  rw [inner_self_eq_norm_sq_to_K, hx] at h
  simpa using h

end BMSZ.Theory.Paper.JAMS
