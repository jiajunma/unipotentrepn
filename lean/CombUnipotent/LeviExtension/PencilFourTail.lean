import CombUnipotent.LeviExtension.PencilDyad

/-! # The second-order operator on the selected pair of two-step strings -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] (Q : ClassicalSpace V)

/-- The second-order operator on the selected pair of two-step strings. -/
def pencilFourTail (u v : V) : End ℂ V :=
  (-(1 / 4) : ℂ) • pencilDyad Q u v

end BMSZ.Theory.LeviExtension.Effective
