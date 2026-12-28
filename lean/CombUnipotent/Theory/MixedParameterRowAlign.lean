import CombUnipotent.Theory.MixedParameterRowPanel

/-! # A unitary carrying one row to another of the same length -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

namespace Reduction
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {R : Type} [DivisionRing R] [StarRing R]

omit [DecidableEq ι] in
theorem scalar_flip (v w : ι → R) : star (scalar v w) = scalar w v := by
  simp [scalar,star_sum]

omit [DecidableEq ι] in
theorem scalar_sub (x y z : ι → R) : scalar x (y-z) = scalar x y - scalar x z := by
  simp only [scalar,Pi.sub_apply,star_sub,mul_sub,Finset.sum_sub_distrib]

omit [DecidableEq ι] in
theorem bisector (x y : ι → R) (he : scalar x x = scalar y y) :
    scalar (x-y) (x-y) = scalar x (x-y) + star (scalar x (x-y)) := by
  have sub (u v w : ι → R) : scalar (u-v) w = scalar u w - scalar v w := by
    simp only [scalar,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [sub,scalar_sub x,scalar_sub y,star_sub,scalar_flip,scalar_flip,he]
  abel

theorem scalar_single (i : ι) (d : R) :
    scalar (Pi.single i d) (Pi.single i d) = d * star d := by
  unfold scalar
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem align (x y : ι → R) (he : scalar x x = scalar y y)
    (hn : ∀ v : ι → R, scalar v v = 0 → v = 0) :
    ∃ k : _root_.unitary (Matrix ι ι R), x ᵥ* k.val = y ∧
      ∀ j, x j = 0 → y j = 0 →
        (∀ i, k.val i j = (1 : Matrix ι ι R) i j) ∧
        ∀ i, k.val j i = (1 : Matrix ι ι R) j i := by
  have hb := bisector x y he
  by_cases h : scalar x (x-y) = 0
  · have e := sub_eq_zero.mp (hn _ (hb.trans (by simp [h])))
    exact ⟨1,by simpa using e,fun _ _ _ ↦ ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩⟩
  refine ⟨⟨_,update_unitary hb h⟩,?_,?_⟩
  · ext j
    rw [row_update,mul_inv_cancel₀ h,one_mul,Pi.sub_apply,sub_sub_cancel]
  intro j hx hy
  constructor <;> intro i <;> simp [update,panel_apply,hx,hy]

end Reduction
end BMSZ.Theory.MixedParameter.Segment
