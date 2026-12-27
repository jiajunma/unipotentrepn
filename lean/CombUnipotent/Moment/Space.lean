import CombUnipotent.Classical.Descent
import CombUnipotent.Classical.Equivariance
import CombUnipotent.Orbit.ParabolicForm

/-! # The graded complex forms used for the two moment maps in Section 4.2 -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

/-- Forget the real structure. Retain the complex form and the involution
defining the complex symmetric subgroup, with its multiplier on the form. -/
structure Space (ε d : ℂ) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  B : LinearMap.BilinForm ℂ V
  S : Module.End ℂ V
  nd : B.Nondegenerate
  swap (x y : V) : B y x = ε * B x y
  inv (x : V) : S (S x) = x
  mult (x y : V) : B (S x) (S y) = d * B x y

variable {ε d : ℂ} {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

namespace Space

def graded (C : ClassicalSpace V) : Space C.ε C.d V :=
  ⟨C.B,C.S,C.nondegenerate,C.B_swap,C.S_sq,C.B_S⟩

def plain (C : ClassicalSpace V) : Space C.ε 1 V :=
  ⟨C.B,1,C.nondegenerate,C.B_swap,fun _ ↦ rfl,fun _ _ ↦ (one_mul _).symm⟩

variable (C : Space ε d V)

theorem reflexive : C.B.IsRefl := by
  intro x y h
  rw [C.swap,h,mul_zero]

theorem move (x y : V) : C.B (C.S x) y = d * C.B x (C.S y) := by
  simpa only [inv] using C.mult x (C.S y)

def dim (a : ℂ) := finrank ℂ (eigenspace C.S a)

variable (D : Space ε d W)

structure Isometry (f : V ≃ₗ[ℂ] W) : Prop where
  form (x y : V) : D.B (f x) (f y) = C.B x y
  grade (x : V) : D.S (f x) = f (C.S x)

variable {C D} {E : Space ε d U} {f : V ≃ₗ[ℂ] W} {g : W ≃ₗ[ℂ] U}

theorem Isometry.symm (h : C.Isometry D f) : D.Isometry C f.symm := by
  constructor
  · intro x y
    rw [← h.form,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  · intro x
    apply f.injective
    rw [← h.grade,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem Isometry.trans (h : C.Isometry D f) (k : D.Isometry E g) :
    C.Isometry E (f.trans g) :=
  ⟨fun x y ↦ (k.form _ _).trans (h.form x y),
    fun x ↦ (k.grade _).trans (congrArg g (h.grade x))⟩

theorem Isometry.refl (C : Space ε d V) : C.Isometry C (LinearEquiv.refl ℂ V) :=
  ⟨fun _ _ ↦ rfl,fun _ ↦ rfl⟩

theorem graded_iff (A : ClassicalSpace V) (f : V ≃ₗ[ℂ] V) :
    (graded A).Isometry (graded A) f ↔ f ∈ A.complexK := by
  rw [A.mem_complexK]
  exact ⟨fun h ↦ ⟨h.form,h.grade⟩, fun h ↦ ⟨h.1,h.2⟩⟩

theorem plain_iff (A : ClassicalSpace V) (f : V ≃ₗ[ℂ] V) :
    (plain A).Isometry (plain A) f ↔ f ∈ A.isometryGroup :=
  ⟨fun h ↦ h.form,fun h ↦ ⟨h,fun _ ↦ rfl⟩⟩

end Space

end BMSZ.Moment
