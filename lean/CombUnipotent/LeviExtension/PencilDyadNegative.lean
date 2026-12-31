import CombUnipotent.LeviExtension.PencilDyadAction
import CombUnipotent.LeviExtension.PencilDyad
import CombUnipotent.LeviExtension.PencilFourSlope
import CombUnipotent.LeviExtension.PencilFourTail

/-! # Negation in the second dyad argument negates the endomorphism -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- Negation in the second dyad argument negates the endomorphism. -/
theorem pencil_dyad_negative {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V} (T : End ℂ V) (u v : V) : pencilDyad Q u (-v) = -pencilDyad Q u v := by
  ext x
  simp [pencilDyad, add_comm]

end BMSZ.Theory.LeviExtension.Effective
