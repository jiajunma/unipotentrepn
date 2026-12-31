import CombUnipotent.LeviExtension.PencilFourSlope
import CombUnipotent.LeviExtension.PencilFourTail

/-! # Scalar symmetry forces the form to vanish on diagonals -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- Scalar symmetry forces the form to vanish on diagonals. -/
theorem pencil_four_zero (he : Q.ε = -1) : ∀ x : V, Q.B x x = 0 := by
  intro x
  have h := Q.B_swap x x
  rw [he] at h
  have h2 : (2 : ℂ) * Q.B x x = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end BMSZ.Theory.LeviExtension.Effective
