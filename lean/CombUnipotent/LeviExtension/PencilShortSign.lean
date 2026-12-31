import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # Linearity of Q.S turns the two eigenvector equations into the desired sign pair -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (x y : V)

/-- Linearity of Q.S turns the two eigenvector equations into the desired sign pair. -/
theorem pencil_short_sign (hx : Q.S x = x) (hy : Q.S y = -y) :
    Q.S (x + y) = x - y ∧ Q.S (x - y) = x + y := by
  constructor
  · rw [map_add, hx, hy, sub_eq_add_neg]
  · rw [map_sub, hx, hy, sub_neg_eq_add]

end BMSZ.Theory.LeviExtension.Effective
