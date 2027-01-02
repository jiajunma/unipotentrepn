import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The phase and the real product factor at a cons. -/
theorem frequency_word_scalar (ξ : ι → ℝ) (i : ι) (a : List ι) :
    Complex.I ^ (i :: a).length * frequencySymbol ξ (i :: a) = (Complex.I * (ξ i : ℂ)) * (Complex.I ^ (a).length * frequencySymbol ξ (a)) := by
  simp only [frequencySymbol, List.length_cons, List.map_cons, List.prod_cons, pow_succ]
  ring

end BMSZ.Theory.Paper.JAMS
