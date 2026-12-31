import CombUnipotent.LeviExtension.PencilFourZero
import CombUnipotent.LeviExtension.PencilFourPair
import CombUnipotent.LeviExtension.PencilDyadAction
import CombUnipotent.LeviExtension.PencilFourTail
import CombUnipotent.LeviExtension.PencilFourSlope

/-! # Evaluate the pencil tail at u and at T u -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- Evaluate the pencil tail at u and at T u. -/
theorem pencil_four_right (he : Q.ε = -1) (ht : T ∈ Q.p) (hu : T (T u) = 0) (hb : Q.B (T u) u = 0) (ha : Q.B u v = 0) (hp : Q.B (T u) v = 1) : pencilFourTail Q u v u = 0 ∧ pencilFourTail Q u v (T u) = (1 / 4 : ℂ) • u := by
  have hBuu : Q.B u u = 0 := pencil_four_zero (Q := Q) he u
  have hpair := pencil_four_pair (Q := Q) (T := T) (u := u) (v := v) he ht hu hb ha hp
  have hvu : Q.B v u = 0 := hpair.1
  have huTu : Q.B u (T u) = 0 := hpair.2.1
  have hvTu : Q.B v (T u) = -1 := hpair.2.2.1
  constructor
  · change (-(1 / 4 : ℂ)) • pencilDyad Q u v u = 0
    rw [pencil_dyad_action u v u, hvu, hBuu]
    simp
  · change (-(1 / 4 : ℂ)) • pencilDyad Q u v (T u) = (1 / 4 : ℂ) • u
    rw [pencil_dyad_action u v (T u), hvTu, huTu]
    simp only [zero_smul, add_zero, smul_neg, neg_smul, one_smul, neg_neg]

end BMSZ.Theory.LeviExtension.Effective
