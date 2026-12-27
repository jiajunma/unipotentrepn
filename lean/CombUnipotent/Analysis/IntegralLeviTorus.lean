import CombUnipotent.Analysis.IntegralLeviPolynomial

/-! # Algebraic characters on a one-dimensional torus -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

open scoped Classical
variable {l : ℕ} {A : StringFamily C l} {k : Kind}

namespace Levi
open BMSZ.Analysis.SectionTen.Moment Polynomial
variable {B : Subgroup (V ≃ₗ[ℂ] V)} {χ : B →* ℂ}
omit [FiniteDimensional ℂ V]

theorem monomial (p : Polynomial ℂ) (h1 : p.eval 1 = 1)
    (hm : ∀ x y : ℂˣ, p.eval (x.val * y.val) = p.eval x.val * p.eval y.val) (z : ℂˣ) :
    p.eval z.val = z.val ^ p.natDegree := by
  have hp : p ≠ 0 := fun h ↦ by simp [h] at h1
  have he : p.comp (Polynomial.C z.val * X) = p * Polynomial.C (p.eval z.val) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun n : ℕ ↦ (n+1:ℂ)) :=
      fun _ _ he ↦ Nat.cast_injective (add_right_cancel he)
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩
    let x := Units.mk0 (n+1:ℂ) (by exact_mod_cast Nat.succ_ne_zero n)
    change (p.comp _).eval x.val = (p * _).eval x.val
    simp only [eval_comp,eval_mul,eval_C,eval_X,hm,mul_comm (p.eval z.val)]
  have ht := congrArg Polynomial.leadingCoeff he
  have hd : (Polynomial.C z.val * X).natDegree ≠ 0 := by
    rw [natDegree_mul (Polynomial.C_ne_zero.mpr (Units.ne_zero z)) X_ne_zero,natDegree_X]
    omega
  rw [leadingCoeff_comp hd,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one,
    leadingCoeff_mul,leadingCoeff_C] at ht
  exact mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp) ht.symm

def Torus (r : ℂˣ →* B) :=
  ∀ φ : Module.Dual ℂ (Module.End ℂ V), ∃ a b c : ℂ, ∀ z : ℂˣ,
    φ (r z).val.toLinearMap = a + b * z.val + c * z.val⁻¹

theorem Torus.laurent {r : ℂˣ →* B} (hr : Torus r) (P : Poly V) :
    ∃ (p : Polynomial ℂ) (m : ℕ), ∀ z : ℂˣ,
      p.eval z.val = ev (r z).val.toLinearMap P * z.val^m := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c,0,fun z ↦ by simp [ev]⟩
  | add u v ih ih' =>
    obtain ⟨p,m,h⟩ := ih
    obtain ⟨q,n,e⟩ := ih'
    refine ⟨p * X^n + q * X^m,m+n,fun z ↦ ?_⟩
    rw [eval_add,eval_mul,eval_mul,eval_pow,eval_pow,eval_X,h,e,map_add,pow_add]
    ring
  | mul_X u φ ih =>
    obtain ⟨p,m,h⟩ := ih
    obtain ⟨a,b,c,e⟩ := hr φ
    refine ⟨p*((Polynomial.C a + Polynomial.C b*X)*X + Polynomial.C c),m+1,fun z ↦ ?_⟩
    simp only [eval_mul,eval_add,eval_X,eval_C,h,map_mul,ev,MvPolynomial.eval_X,e,pow_succ]
    have hn := Units.ne_zero z
    field_simp

theorem AlgebraicOn.torus (h : AlgebraicOn χ) {r : ℂˣ →* B} (hr : Torus r) :
    ∃ k : ℤ, ∀ z : ℂˣ, χ (r z) = z.val ^ k := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨p,m,h⟩ := hr.laurent P
  have he (z) : p.eval (z:ℂˣ).val = χ (r z) * z.val^m := by rw [h,hP]
  have h1 := he 1
  simp only [map_one,Units.val_one,one_pow,one_mul] at h1
  have hm (x y : ℂˣ) : p.eval (x.val*y.val) = p.eval x.val * p.eval y.val := by
    rw [← Units.val_mul,he,he,he,Units.val_mul,map_mul,map_mul,mul_pow]
    ring
  refine ⟨(p.natDegree:ℤ)-m,fun z ↦ ?_⟩
  rw [zpow_sub₀ (Units.ne_zero z),zpow_natCast,zpow_natCast,← monomial p h1 hm z,
    he,mul_div_cancel_right₀ _ (pow_ne_zero _ (Units.ne_zero z))]

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
