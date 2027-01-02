import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Conjugation reverses a purely imaginary real frequency. -/
theorem frequency_word_conjugate (x : ℝ) : conj (Complex.I * (x : ℂ)) = -(Complex.I * (x : ℂ)) := by
  simp [neg_mul]

end BMSZ.Theory.Paper.JAMS
