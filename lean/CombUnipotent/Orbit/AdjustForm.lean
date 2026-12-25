import CombUnipotent.Orbit.JordanSimilarity
import CombUnipotent.Orbit.OperatorRoot

/-! # Changing a linear intertwiner into an isometric one -/

noncomputable section

namespace BMSZ.Orbit.Jordan
open Module LinearMap ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] {T : Module.End ℂ V} {U : Module.End ℂ W}
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V ≃ₗ[ℂ] W}

/-- Compare the original form with the pullback through f. -/
def ratio (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V ≃ₗ[ℂ] W) : Module.End ℂ V :=
  (C.B.toDual C.nondegenerate).symm.toLinearMap ∘ₗ D.B.comp f.toLinearMap f.toLinearMap

theorem ratio_apply (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V ≃ₗ[ℂ] W) (x y : V) :
    C.B (ratio C D f x) y = D.B (f x) (f y) :=
  congrArg (fun g : Module.Dual ℂ V ↦ g y) ((C.B.toDual C.nondegenerate).apply_symm_apply
    (D.B.comp f.toLinearMap f.toLinearMap x))

theorem ratio_injective (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V ≃ₗ[ℂ] W) :
    Function.Injective (ratio C D f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply f.injective
  rw [map_zero]
  apply D.nondegenerate.1
  intro z
  obtain ⟨y,rfl⟩ := f.surjective z
  rw [← ratio_apply C,hx,map_zero,LinearMap.zero_apply]

theorem ratio_adjoint (he : C.ε = D.ε) (f : V ≃ₗ[ℂ] W) (x y : V) :
    C.B (ratio C D f x) y = C.B x (ratio C D f y) := by
  rw [ratio_apply,C.B_swap (ratio C D f y) x,ratio_apply,he,← D.B_swap]

theorem ratio_commute (ht : T ∈ C.g) (hu : U ∈ D.g) (hf : ∀ x, U (f x) = f (T x)) (x : V) :
    T (ratio C D f x) = ratio C D f (T x) := by
  apply sub_eq_zero.mp
  apply C.nondegenerate.1
  intro y
  rw [map_sub,LinearMap.sub_apply,eq_neg_of_add_eq_zero_left (ht _ y),
    ratio_apply,ratio_apply,← hf,← hf,eq_neg_of_add_eq_zero_left (hu _ _),sub_self]

theorem ratio_real (hf : ∀ x, D.J (f x) = f (C.J x)) (x : V) :
    C.J (ratio C D f x) = ratio C D f (C.J x) := by
  apply sub_eq_zero.mp
  apply C.nondegenerate.1
  intro y
  obtain ⟨y,rfl⟩ := C.J_surjective y
  rw [map_sub,LinearMap.sub_apply,C.B_J,ratio_apply,ratio_apply,← hf,← hf,D.B_J,sub_self]

variable {q : Polynomial ℂ}

def correction (h : Polynomial.aeval (ratio C D f) q * Polynomial.aeval (ratio C D f) q =
    ratio C D f) : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofInjectiveEndo (Polynomial.aeval (ratio C D f) q) (by
    intro x y he
    apply ratio_injective C D f
    rw [← h,Module.End.mul_eq_comp,comp_apply,comp_apply,he])

theorem correction_apply (he : C.ε = D.ε)
    (h : Polynomial.aeval (ratio C D f) q * Polynomial.aeval (ratio C D f) q = ratio C D f)
    (x y : V) : C.B (correction h x) (correction h y) = D.B (f x) (f y) := by
  let A := Polynomial.aeval (ratio C D f) q
  change C.B (A x) (A y) = _
  rw [← SquareRoot.eval_adjoint (ratio_adjoint he f) q (A x) y]
  change C.B ((A*A) x) y = _
  rw [show A*A = ratio C D f from h,ratio_apply]

theorem adjusted (he : C.ε = D.ε) (ht : T ∈ C.g) (hu : U ∈ D.g)
    (hf : ∀ x, U (f x) = f (T x))
    (h : Polynomial.aeval (ratio C D f) q * Polynomial.aeval (ratio C D f) q = ratio C D f) :
    let g := (correction h).symm.trans f
    (∀ x y, D.B (g x) (g y) = C.B x y) ∧ (∀ x, U (g x) = g (T x)) := by
  have hc (x) : T (correction h x) = correction h (T x) :=
    SquareRoot.eval_commute (ratio_commute ht hu hf) q x
  constructor
  · intro x y
    dsimp only [LinearEquiv.trans_apply]
    rw [← correction_apply he h,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  · intro x
    dsimp only [LinearEquiv.trans_apply]
    rw [hf]
    apply congrArg f
    apply (correction h).injective
    rw [← hc,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end BMSZ.Orbit.Jordan
