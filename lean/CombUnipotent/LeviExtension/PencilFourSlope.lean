import CombUnipotent.LeviExtension.PencilDyad

/-! # The first-order operator on the selected pair of two-step strings -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] (Q : ClassicalSpace V)

/-- The first-order operator on the selected pair of two-step strings. -/
def pencilFourSlope (T : End ℂ V) (u v : V) : End ℂ V :=
  (1 / 2 : ℂ) • (pencilDyad Q u (T v) - pencilDyad Q v (T u))

end BMSZ.Theory.LeviExtension.Effective
