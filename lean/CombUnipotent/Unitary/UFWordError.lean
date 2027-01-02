import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A vanishing error paired against a bounded tail has zero limit. -/
theorem frequency_word_error (e y : ℕ → V) (he : Tendsto e atTop (𝓝 0)) (hy : ∃ C : ℝ, ∀ n, ‖y n‖ ≤ C) : Tendsto (fun n : ℕ => ⟪e n, y n⟫_ℂ) atTop (𝓝 (0)) := by
  obtain ⟨C, hC⟩ := hy
  have hnorm : Tendsto (fun n : ℕ => ‖e n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using he.norm
  have hlim : Tendsto (fun n : ℕ => ‖e n‖ * C) atTop (𝓝 (0 : ℝ)) := by
    have h := hnorm.mul_const C
    simpa only [zero_mul] using h
  refine squeeze_zero_norm (fun n => ?_) hlim
  exact (norm_inner_le_norm (e n) (y n)).trans
    (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))

end BMSZ.Theory.Paper.JAMS
