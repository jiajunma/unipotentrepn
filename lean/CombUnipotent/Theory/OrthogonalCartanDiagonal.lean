import CombUnipotent.Theory.OrthogonalCartanWitt

/-! # The actual split diagonal subgroup of the real orthogonal group -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

variable {n r : ℕ}

theorem pair_scale (a : Torus n) (v w : Plane n) : pair (scale a v) (scale a w) = pair v w := by
  simp only [pair,dotProduct,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hn : ((a i).val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (a i).ne_zero
  simp only [scale,Complex.ofReal_inv]
  field_simp

def diagonal (r : ℕ) (a : Torus n) : Space n r ≃ₗ[ℂ] Space n r :=
  (witt n r).symm.trans (((GenuineCartan.linear a).prodCongr
    (LinearEquiv.refl ℂ (Coord r))).trans (witt n r))

theorem diagonal_witt (a : Torus n) (v : Witt n r) :
    diagonal r a (witt n r v) = witt n r (scale a v.1,v.2) := by
  unfold diagonal
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem real (r : ℕ) (a : Torus n) : diagonal r a ∈ (orthogonal n (n+r)).realGroup := by
  constructor
  · intro x y
    obtain ⟨v,rfl⟩ := (witt n r).surjective x
    obtain ⟨w,rfl⟩ := (witt n r).surjective y
    rw [diagonal_witt,diagonal_witt,witt_form,witt_form,pair_scale]
  intro x
  obtain ⟨v,rfl⟩ := (witt n r).surjective x
  change star (diagonal r a (witt n r v)) = diagonal r a (star (witt n r v))
  rw [diagonal_witt,← witt_star,← witt_star,diagonal_witt]
  exact congrArg (witt n r) (Prod.ext ((GenuineCartan.axis n a).property.2 v.1) rfl)

def axis (n r : ℕ) : Torus n →* (orthogonal n (n+r)).realGroup where
  toFun a := ⟨diagonal r a,real r a⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨v,rfl⟩ := (witt n r).surjective x
    change diagonal r 1 (witt n r v) = witt n r v
    rw [diagonal_witt,GenuineCartan.scale_one]
  map_mul' a b := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨v,rfl⟩ := (witt n r).surjective x
    change diagonal r (a*b) (witt n r v) = diagonal r a (diagonal r b (witt n r v))
    rw [diagonal_witt,diagonal_witt,diagonal_witt,GenuineCartan.scale_mul]

theorem axis_injective : Function.Injective (axis n r) := by
  intro a b he
  apply GenuineCartan.injective_axis
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  have hu : diagonal r a (witt n r (v,0)) = diagonal r b (witt n r (v,0)) :=
    congrArg (fun x ↦ x.val (witt n r (v,0))) he
  rw [diagonal_witt,diagonal_witt] at hu
  exact congrArg Prod.fst ((witt n r).injective hu)

end BMSZ.Theory.OrthogonalCartan
