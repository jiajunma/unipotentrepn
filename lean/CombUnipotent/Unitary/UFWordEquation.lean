import CombUnipotent.Unitary.UFWordValue
import CombUnipotent.Unitary.UFWordDegree
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A scalar identity gives the finite sum at the common positive or zero degree. -/
theorem frequency_word_equation (D : ℕ → ι → V →ₗ[ℂ] V) (u : ℕ → V) (h : ℕ → ℝ) (r : ℕ) (F : Finset τ) (w : τ → List ι) (c : τ → ℂ) (b : ℂ) (hu : ∀ n, ‖u n‖ = 1) (hj : ∀ t ∈ F, (w t).length ≤ r) (hid : ∀ n, (∑ t ∈ F, c t • frequencyWord (D n) (w t) (u n)) = b • (u n)) (n : ℕ) : (∑ t ∈ F, (c t) * ((h n : ℂ) ^ (r - (w t).length) * ⟪u n, frequencyWord (fun i => (h n : ℂ) • D n i) (w t) (u n)⟫_ℂ)) = (h n : ℂ) ^ r * b := by
  rw [← frequency_word_value (D n) (u n) (hu n) F w c b (hid n), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [frequency_word_degree (D n) (u n) (h n : ℂ) r (w t) (hj t ht)]
  ring

end BMSZ.Theory.Paper.JAMS
