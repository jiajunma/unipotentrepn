import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Any positive power of the real scale tends to zero in the complex numbers. -/
theorem frequency_word_positive (h : ℕ → ℝ) (hz : Tendsto h atTop (𝓝 0)) (r : ℕ) (hr : 0 < r) : Tendsto (fun n : ℕ => (h n : ℂ) ^ r) atTop (𝓝 ((0 : ℂ))) := by
  have h' : Tendsto (Complex.ofReal ∘ h) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hz
  simpa only [Function.comp_apply, Complex.ofReal_zero, zero_pow hr.ne'] using h'.pow r

end BMSZ.Theory.Paper.JAMS
