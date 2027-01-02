import CombUnipotent.Unitary.UFWordPositive
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The highest degree survives and every shorter word vanishes. -/
theorem frequency_word_term (D : ℕ → ι → V →ₗ[ℂ] V) (u : ℕ → V) (h : ℕ → ℝ) (ξ : ι → ℝ) (r : ℕ) (a : List ι) (b : ℂ) (hz : Tendsto h atTop (𝓝 0)) (hj : a.length ≤ r) (hc : Tendsto (fun n : ℕ => ⟪u n, frequencyWord (fun i => (h n : ℂ) • D n i) (a) (u n)⟫_ℂ) atTop (𝓝 (Complex.I ^ (a).length * frequencySymbol ξ (a)))) : Tendsto (fun n : ℕ => (b) * ((h n : ℂ) ^ (r - (a).length) * ⟪u n, frequencyWord (fun i => (h n : ℂ) • D n i) (a) (u n)⟫_ℂ)) atTop (𝓝 (Complex.I ^ r * (if (a).length = r then (b) * frequencySymbol ξ (a) else 0))) := by
  by_cases hlen : a.length = r
  · subst r
    rw [if_pos rfl]
    simp only [Nat.sub_self, pow_zero, one_mul]
    have heq : Complex.I ^ a.length * (b * frequencySymbol ξ a) =
        b * (Complex.I ^ a.length * frequencySymbol ξ a) := by
      ring
    rw [heq]
    exact hc.const_mul b
  · have hpos : 0 < r - a.length := by omega
    have hmul := ((frequency_word_positive h hz (r - a.length) hpos).mul hc).const_mul b
    simpa only [if_neg hlen, zero_mul, mul_zero] using hmul

end BMSZ.Theory.Paper.JAMS
