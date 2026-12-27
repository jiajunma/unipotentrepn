import CombUnipotent.Theory.GenuineCartanBlocks

/-! # Transport of symplectic coordinates to a classified real group -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {C : ClassicalSpace V} {E : ClassicalSpace W} (u : V ≃ₗ[ℂ] W)
    (hJ : ∀ x, u (C.J x) = E.J (u x)) (hL : ∀ x, u (C.L x) = E.L (u x))
    (hB : ∀ x y, E.B (u x) (u y) = C.B x y)

/-- Write a real isometry of the given space in the chosen coordinates. -/
def write : E.realGroup ≃* C.realGroup where
  toFun g := by
    refine ⟨u.trans (g.val.trans u.symm),?_,?_⟩
    · intro x y
      simp only [LinearEquiv.trans_apply,← hB,LinearEquiv.apply_symm_apply]
      exact g.property.1 _ _
    intro x
    apply u.injective
    simp only [LinearEquiv.trans_apply,hJ,LinearEquiv.apply_symm_apply]
    exact g.property.2 _
  invFun g := by
    refine ⟨u.symm.trans (g.val.trans u),?_,?_⟩
    · intro x y
      obtain ⟨x,rfl⟩ := u.surjective x
      obtain ⟨y,rfl⟩ := u.surjective y
      simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,hB]
      exact g.property.1 _ _
    intro x
    obtain ⟨x,rfl⟩ := u.surjective x
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,← hJ]
    exact congrArg u (g.property.2 _)
  left_inv g := Subtype.ext (LinearEquiv.ext fun x ↦ by simp)
  right_inv g := Subtype.ext (LinearEquiv.ext fun x ↦ by simp)
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change u.symm (g.val (h.val (u x))) = u.symm (g.val (u (u.symm (h.val (u x)))))
    rw [LinearEquiv.apply_symm_apply]

theorem write_apply (g : E.realGroup) (x : V) :
    u ((write u hJ hB g).val x) = g.val (u x) := u.apply_symm_apply _

include hL in
theorem maximal (g : E.realGroup) (h : (write u hJ hB g).val ∈ C.compactGroup) :
    g.val ∈ E.compactGroup := by
  refine ⟨g.property,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := u.surjective y
  rw [← write_apply u hJ hB g x,← hL,h.2 x,write_apply, hL]

end BMSZ.Theory.GenuineCartan
