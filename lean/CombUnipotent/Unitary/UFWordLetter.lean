import CombUnipotent.Unitary.UFWordError
import CombUnipotent.Unitary.UFWordSeparate
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The limit for one more operator needs only the bounded tail vectors. -/
theorem frequency_word_letter (B : ℕ → V →ₗ[ℂ] V) (u : ℕ → V) (y : ℕ → V) (x : ℝ) (c : ℂ) (hs : ∀ n, ⟪u n, B n (y n)⟫_ℂ = -⟪B n (u n), y n⟫_ℂ) (he : Tendsto (fun n : ℕ => B n (u n) - (Complex.I * (x : ℂ)) • u n) atTop (𝓝 (0))) (hb : ∃ C : ℝ, ∀ n, ‖y n‖ ≤ C) (hc : Tendsto (fun n : ℕ => ⟪u n, y n⟫_ℂ) atTop (𝓝 (c))) : Tendsto (fun n : ℕ => ⟪u n, B n (y n)⟫_ℂ) atTop (𝓝 ((Complex.I * (x : ℂ)) * c)) := by
  have h0 := frequency_word_error
    (fun n => B n (u n) - (Complex.I * (x : ℂ)) • u n) y he hb
  have h := (hc.const_mul (Complex.I * (x : ℂ))).sub h0
  simp only [sub_zero] at h
  have heq : (fun n : ℕ => ⟪u n, B n (y n)⟫_ℂ) =
      fun n : ℕ => (Complex.I * (x : ℂ)) * ⟪u n, y n⟫_ℂ -
        ⟪B n (u n) - (Complex.I * (x : ℂ)) • u n, y n⟫_ℂ := by
    funext n
    exact frequency_word_separate (B n) (u n) (y n) x (hs n)
  rw [heq]
  exact h

end BMSZ.Theory.Paper.JAMS
