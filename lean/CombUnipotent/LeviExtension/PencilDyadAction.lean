import CombUnipotent.LeviExtension.PencilDyad
import CombUnipotent.LeviExtension.PencilFourSlope
import CombUnipotent.LeviExtension.PencilFourTail

/-! # Unfold the pencil dyad and evaluate it pointwise -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- Unfold the pencil dyad and evaluate it pointwise. -/
theorem pencil_dyad_action : ∀ x : V, pencilDyad Q u v x = Q.B v x • u + Q.B u x • v := by
  intro x
  simp [pencilDyad]

end BMSZ.Theory.LeviExtension.Effective
