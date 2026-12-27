import CombUnipotent.Analysis.CompactVacuumActive

/-! # A square root in the compact group away from the eigenvalue minus one -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}

namespace Inactive
open Polar.Conjugacy Module
open scoped ComplexConjugate


theorem preserves (a : C.realGroup) (ha : a.val ∈ C.compactGroup) (x y) :
    C.h (a.val x) (a.val y) = C.h x y := by
  rw [ClassicalSpace.h,ha.2,a.property.2,a.property.1]
  rfl

theorem hadd (C : ClassicalSpace V) (x y z) : C.h (x+y) z = C.h x z + C.h y z := by
  simp [ClassicalSpace.h]

theorem hadd' (C : ClassicalSpace V) (x y z) : C.h x (y+z) = C.h x y + C.h x z := by
  simp [ClassicalSpace.h]

def shift (a : C.realGroup) : End ℂ V := 1 + a.val.toLinearMap

theorem shift_apply (a : C.realGroup) (x) : shift a x = x + a.val x := rfl

theorem compatible_shift (a : C.realGroup) (ha : a.val ∈ C.compactGroup) :
    Compatible (C := C) 1 1 (shift a) where
  inter _ := rfl
  real x := by rw [shift_apply,shift_apply,map_add,a.property.2]
  grade x := by rw [shift_apply,shift_apply,map_add,ha.2]

variable [FiniteDimensional ℂ V]

theorem realize (p : End ℂ V)
    (hj : ∀ v, p (C.J v) = C.J (p v)) (hl : ∀ v, p (C.L v) = C.L (p v))
    (hh : ∀ x y, C.h (p x) (p y) = C.h x y) :
    ∃ k : C.realGroup, k.val ∈ C.compactGroup ∧ ∀ x, k.val x = p x := by
  have hi : Function.Injective p := by
    intro x y h
    exact h_ext C (fun z ↦ by rw [← hh x z,← hh y z,h])
  let e := LinearEquiv.ofBijective p ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have he : e ∈ C.isometryGroup := by
    intro x y
    obtain ⟨v,rfl⟩ := L_surj C x
    obtain ⟨w,rfl⟩ := C.J_surjective y
    change C.B (p (C.L v)) (p (C.J w)) = _
    rw [hl,hj]
    exact hh v w
  have hr : e ∈ C.realGroup := ⟨he,fun v ↦ (hj v).symm⟩
  exact ⟨⟨e,hr⟩,⟨hr,fun v ↦ (hl v).symm⟩,fun _ ↦ rfl⟩

theorem gram_shift (a : C.realGroup) (ha : a.val ∈ C.compactGroup) (x) :
    a.val (gram C (shift a) x) = shift a (shift a x) := by
  apply h_ext C
  intro z
  obtain ⟨y,rfl⟩ := a.val.surjective z
  rw [preserves a ha,gram_apply,shift_apply a (shift a x),hadd,preserves a ha,shift_apply a y,hadd',
    add_comm]

theorem square (a : C.realGroup) (ha : a.val ∈ C.compactGroup) (hi : Function.Injective (shift a)) :
    ∃ b : C.realGroup, b.val ∈ C.compactGroup ∧ b*b = a := by
  obtain ⟨D⟩ := Polar.Conjugacy.spectrum C hi
  have h := normalized (compatible_shift a ha) (by simp) (by simp) D
  obtain ⟨b,hb,he⟩ := realize _ h.real h.grade D.isometry
  have hcomm (x) : gram C (shift a) (shift a x) = shift a (gram C (shift a) x) := by
    apply a.val.injective
    rw [gram_shift a ha]
    have e (y) : a.val (shift a y) = shift a (a.val y) := by rw [shift_apply,shift_apply,map_add]
    rw [e,gram_shift a ha]
  refine ⟨b,hb,Subtype.ext (LinearEquiv.ext fun x ↦ ?_)⟩
  change b.val (b.val x) = a.val x
  rw [he,he,LinearMap.comp_apply,LinearMap.comp_apply,D.commute (shift a) hcomm,
    ← gram_shift a ha,← D.commute (gram C (shift a)) (fun _ ↦ rfl),D.square]

end Inactive
end BMSZ.Analysis.Symplectic.Two
