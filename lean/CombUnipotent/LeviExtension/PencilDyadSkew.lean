import CombUnipotent.LeviExtension.PencilDyadAction
import CombUnipotent.LeviExtension.PencilDyad
import CombUnipotent.LeviExtension.PencilFourSlope
import CombUnipotent.LeviExtension.PencilFourTail

/-! # The pencil dyad belongs to Q.g when Q.ε equals -1 -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- The pencil dyad belongs to Q.g when Q.ε equals -1. -/
theorem pencil_dyad_skew (u v : V) (he : Q.ε = -1) : pencilDyad Q u v ∈ Q.g := by
  intro x y
  have hx : pencilDyad Q u v x = Q.B v x • u + Q.B u x • v :=
    pencil_dyad_action (Q := Q) (u := u) (v := v) x
  have hy : pencilDyad Q u v y = Q.B v y • u + Q.B u y • v :=
    pencil_dyad_action (Q := Q) (u := u) (v := v) y
  rw [hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Q.B_swap u x, Q.B_swap v x, he]
  ring

end BMSZ.Theory.LeviExtension.Effective
