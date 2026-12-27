import CombUnipotent.Analysis.CartanLieExponential

/-! # The exponentials of real skew endomorphisms preserve the classical structure -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

def J (C : ClassicalSpace V) : Module.End ℝ V where
  toFun := C.J
  map_add' := C.J.map_add
  map_smul' r v := by
    change C.J (r • v) = r • C.J v
    rw [← IsScalarTower.algebraMap_smul ℂ,← IsScalarTower.algebraMap_smul ℂ r (C.J v),
      map_smulₛₗ]
    simp

def real (C : ClassicalSpace V) : Submodule ℝ (Module.End ℂ V) where
  carrier := {A | A ∈ C.g ∧ C.IsReal A}
  zero_mem' := ⟨C.g.zero_mem,by intro x; simp⟩
  add_mem' := by
    rintro A D ⟨ha,hA⟩ ⟨hd,hD⟩
    exact ⟨C.g.add_mem ha hd,fun x ↦ by simp [hA x,hD x]⟩
  smul_mem' := by
    rintro a A ⟨ha,hA⟩
    refine ⟨(C.g.restrictScalars ℝ).smul_mem a ha,fun x ↦ ?_⟩
    change J C (a • A x) = a • A (C.J x)
    rw [map_smul]
    exact congrArg (a • ·) (hA x)

theorem theta_eq (A : Module.End ℂ V) :
    C.theta A = A ↔ ∀ x, C.L (A x) = A (C.L x) := by
  constructor
  · intro h x
    rw [← C.theta_L,h]
  intro h
  ext x
  obtain ⟨y,rfl⟩ : ∃ y, C.L y = x :=
    ⟨C.d • C.L x,by rw [map_smul,C.L_sq,smul_smul,C.d_sq,one_smul]⟩
  rw [C.theta_L,h]

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
    (E : Module.End ℂ V ≃ₐ[ℝ] B)

theorem ex_commute {A : Module.End ℂ V} {D : Module.End ℝ V}
    (h : ∀ x, D (A x) = A (D x)) (x : V) : D (ex E A x) = ex E A (D x) := by
  refine compare E (D.comp (ev x)) (ev (D x)) A A ?_
  intro n
  change D ((A^n) x) = (A^n) (D x)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,h,ih,mul_apply_eq_comp]

theorem ex_adjoint {A : Module.End ℂ V} (ha : A ∈ C.g) (x y : V) :
    C.B (ex E A x) y = C.B x (ex E (-A) y) := by
  refine compare E (((C.B.flip y).restrictScalars ℝ).comp (ev x))
    (((C.B x).restrictScalars ℝ).comp (ev y)) A (-A) ?_
  intro n
  change C.B ((A^n) x) y = C.B x (((-A)^n) y)
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' A,pow_succ (-A),mul_apply_eq_comp,mul_apply_eq_comp,
      eq_neg_of_add_eq_zero_left (ha _ _),ih,LinearMap.neg_apply,map_neg,map_neg]

def exEquiv (A : Module.End ℂ V) : V ≃ₗ[ℂ] V where
  toLinearMap := ex E A
  invFun := ex E (-A)
  left_inv := by
    intro x
    have he := ex_inv E (-A)
    rw [neg_neg] at he
    exact DFunLike.congr_fun he x
  right_inv x := DFunLike.congr_fun (ex_inv E A) x

theorem ex_real {A : Module.End ℂ V} (ha : A ∈ real C) : exEquiv E A ∈ C.realGroup := by
  refine ⟨?_,fun x ↦ ex_commute E (A := A) (D := J C) ha.2 x⟩
  intro x y
  change C.B (ex E A x) (ex E A y) = _
  rw [ex_adjoint E ha.1]
  exact congrArg (C.B x) ((exEquiv E A).symm_apply_apply y)

theorem ex_compact {A : Module.End ℂ V} (ha : A ∈ real C) (ht : C.theta A = A) :
    exEquiv E A ∈ C.compactGroup :=
  ⟨ex_real E ha,fun x ↦ ex_commute E (A := A) (D := C.L.restrictScalars ℝ)
    ((theta_eq A).mp ht) x⟩

end BMSZ.Analysis.Polar.Lie
