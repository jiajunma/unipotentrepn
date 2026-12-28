import CombUnipotent.Theory.MixedBoundFinite

/-! # Adjoining a summand in the remaining kernel -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical

variable {R : Type} [Ring R] {I J K : TwoSidedIdeal R}


def FreeImage (I : TwoSidedIdeal R) (W : Ideal R) (x : R) : Prop :=
  x ∈ W ∧ ∀ r ∈ W, r*x ∈ I → r ∈ I

variable {W : Ideal R} {x y : R}

theorem FreeImage.reduce (hx : FreeImage I W x) (hy : y*x ∈ I)
    (r : R) (he : r*(x+y) ∈ I) : r*x ∈ I ∧ r*y ∈ I := by
  rw [mul_add] at he
  have h : r*x ∈ I := by
    apply hx.2 _ (W.smul_mem _ hx.1)
    have ht := I.mul_mem_right _ x he
    rw [add_mul,mul_assoc r y] at ht
    simpa using I.sub_mem ht (I.mul_mem_left r _ hy)
  exact ⟨h,by simpa using I.sub_mem he h⟩

theorem FreeImage.grow (hx : FreeImage I W x) (hy : y*x ∈ I)
    (hn : y ∉ I) (hs : ∀ r, r*y*y ∈ I → r*y ∈ I) :
    ∃ W' : Ideal R, W < W' ∧ FreeImage I W' (x+y) := by
  let Y := LinearMap.range (LinearMap.mulRight R y)
  have hY : y ∈ Y := ⟨1,one_mul y⟩
  refine ⟨W ⊔ Y,⟨le_sup_left,fun he ↦ hn (hx.2 _ (he (Submodule.mem_sup_right hY)) hy)⟩,
    Submodule.add_mem_sup hx.1 hY,?_⟩
  intro r hr he
  obtain ⟨w,hw,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hr
  rw [LinearMap.mulRight_apply] at *
  obtain ⟨e₁,e₂⟩ := hx.reduce hy _ he
  have hw' : w ∈ I := by
    apply hx.2 _ hw
    rw [add_mul,mul_assoc z y] at e₁
    simpa using I.sub_mem e₁ (I.mul_mem_left z _ hy)
  refine I.add_mem hw' (hs z ?_)
  rw [add_mul] at e₂
  simpa using I.sub_mem e₂ (I.mul_mem_right _ y hw')

end BMSZ.Theory.MixedBound
