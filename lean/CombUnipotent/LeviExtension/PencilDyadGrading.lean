import CombUnipotent.LeviExtension.PencilDyadAction
import CombUnipotent.LeviExtension.PencilDyad
import CombUnipotent.LeviExtension.PencilFourSlope
import CombUnipotent.LeviExtension.PencilFourTail

/-! # The pencil dyad satisfies the required sign grading under S -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- The pencil dyad satisfies the required sign grading under S. -/
theorem pencil_dyad_grading {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V} (T : End ℂ V) (u v : V) (hd : Q.d = -1) : ∀ x : V, Q.S (pencilDyad Q u v x) = -pencilDyad Q (Q.S u) (Q.S v) (Q.S x) := by
  intro x
  simp only [pencil_dyad_action, map_add, map_smul]
  simp only [Q.B_S, hd]
  module

end BMSZ.Theory.LeviExtension.Effective
