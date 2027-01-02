import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A nonzero power of the phase can be canceled in the limiting identity. -/
theorem frequency_word_cancel (r : ℕ) (x : ℂ) (y : ℕ → ℂ) (hc : Tendsto y atTop (𝓝 (Complex.I ^ r * x))) (hz : Tendsto y atTop (𝓝 0)) : x = 0 := by
  exact (mul_eq_zero.mp (tendsto_nhds_unique hc hz)).resolve_left
    (pow_ne_zero r Complex.I_ne_zero)

end BMSZ.Theory.Paper.JAMS
