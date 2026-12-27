import CombUnipotent.Cayley.Root

/-! # Positivity and both symmetries of the bilinear form ratio -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Polar
open Polynomial

variable {C : ClassicalSpace V} [FiniteDimensional ℂ V]

open Moment.Space

abbrev ratio (C : ClassicalSpace V) (f : V ≃ₗ[ℂ] V) :=
  (graded C).ratio (graded C) f

variable (C) (f : V ≃ₗ[ℂ] V)

theorem form (x y : V) : C.B (ratio C f x) y = C.B (f x) (f y) :=
  (graded C).ratio_apply _ _ x y

theorem j (hf : ∀ x, C.J (f x) = f (C.J x)) (x : V) :
    C.J (ratio C f x) = ratio C f (C.J x) := by
  apply sub_eq_zero.mp
  apply C.nondegenerate.1
  intro z
  obtain ⟨y,rfl⟩ := C.J_surjective z
  rw [LinearMap.BilinForm.sub_left,C.B_J,form,form,← hf,← hf,C.B_J,sub_self]

theorem l (hf : ∀ x, C.L (f x) = f (C.L x)) (x : V) :
    C.L (ratio C f x) = ratio C f (C.L x) := by
  apply sub_eq_zero.mp
  apply C.nondegenerate.1
  intro z
  obtain ⟨y,rfl⟩ := Reflection.onto C z
  rw [LinearMap.BilinForm.sub_left,C.B_L,form,form,← hf,← hf,C.B_L,sub_self]

theorem existence (hj : ∀ x, C.J (f x) = f (C.J x)) (hl : ∀ x, C.L (f x) = f (C.L x)) :
    ∃ q : ℂ[X], aeval (ratio C f) q * aeval (ratio C f) q = ratio C f ∧
      ∀ x, C.J (aeval (ratio C f) q x) = aeval (ratio C f) q (C.J x) := by
  apply root _ _ (j C f hj)
  · intro x y
    rw [ClassicalSpace.h,ClassicalSpace.h,l C f hl,j C f hj]
    exact (graded C).ratio_adjoint (graded C) f _ _
  · intro x hx
    rw [ClassicalSpace.h,l C f hl,form,← hl,← hj]
    exact C.h_pos (fun h ↦ hx (f.injective (h.trans (map_zero f).symm)))

end Polar

end BMSZ.Cayley
