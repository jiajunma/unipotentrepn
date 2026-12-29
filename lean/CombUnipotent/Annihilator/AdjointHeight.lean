import CombUnipotent.Annihilator.BoundedEigen
import CombUnipotent.Annihilator.NegativeWords
import CombUnipotent.Annihilator.PositiveHeight

/-! # A uniform bound for arbitrary words of negative roots -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module IterDegree
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- Right brackets agree with commuting an operator past a generator. -/
def rightBracket (a : R.positive) : End ℂ D.L where
  toFun X := ⁅X,R.negative a⁆
  map_add' _ _ := add_lie _ _ _
  map_smul' _ _ := smul_lie _ _ _

theorem right_weight (H : B.h) (a : R.positive) :
    IterDegree.bracket (LieAlgebra.ad ℂ D.L H.val) (R.rightBracket a) =
      (-a.val H) • R.rightBracket a := by
  ext X
  change ⁅H.val,⁅X,R.negative a⁆⁆ - ⁅⁅H.val,X⁆,R.negative a⁆ =
    (-a.val H) • ⁅X,R.negative a⁆
  rw [leibniz_lie,add_sub_cancel_left,(R.negative_root a).2 H,lie_smul]
  rfl

theorem iter_gen (l : List R.positive) (X : D.L) :
    iter R.lower (D.gen X) l = D.gen (successive R.rightBracket l X) := by
  induction l generalizing X with
  | nil => rfl
  | cons a l ih =>
    rw [iter,lower,← D.bracket_gen,ih]
    rfl

theorem height_of_positive (h : R.PositiveDirection) : R.HeightBound := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨c,hc⟩ := bounded R.rightBracket (LieAlgebra.ad ℂ D.L H.val)
    (fun a ↦ -a.val H) (R.right_weight H) (fun a ↦ by rw [Complex.neg_re]; exact neg_le_neg (hH a))
  refine ⟨c,filtered D.pbw c ?_⟩
  intro X l hl
  change iter R.lower (D.gen X) l = 0
  rw [R.iter_gen,hc l hl,LinearMap.zero_apply,map_zero]

theorem height_bound (Q : R.Lattice) (h : RootGeometry R) : R.HeightBound :=
  R.height_of_positive (R.positive_direction Q h)

end BMSZ.Counting.Continuation.AV.Flag.Roots
