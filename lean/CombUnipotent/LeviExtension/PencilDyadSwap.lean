import CombUnipotent.LeviExtension.PencilDyadAction
import CombUnipotent.LeviExtension.PencilDyad
import CombUnipotent.LeviExtension.PencilFourSlope
import CombUnipotent.LeviExtension.PencilFourTail

/-! # The pencil dyad is symmetric in its two vector arguments by addition commutativity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- The pencil dyad is symmetric in its two vector arguments by addition commutativity. -/
theorem pencil_dyad_swap : pencilDyad Q v u = pencilDyad Q u v := by
  unfold pencilDyad
  exact add_comm _ _

end BMSZ.Theory.LeviExtension.Effective
