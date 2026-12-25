import CombUnipotent.Orbit.PolynomialRoot

/-! # Polynomial roots of invertible operators and their symmetries -/

noncomputable section

namespace BMSZ.Orbit.SquareRoot
open Module LinearMap Polynomial
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A T : Module.End ℂ V}
  {B : LinearMap.BilinForm ℂ V} {J : V →ₗ⋆[ℂ] V}

theorem remove_zero (hi : Function.Injective A) {p : ℂ[X]} (hp : p ≠ 0)
    (he : aeval A p = 0) : ∃ r : ℂ[X], r.eval 0 ≠ 0 ∧ aeval A r = 0 := by
  by_cases h : p.eval 0 = 0
  · obtain ⟨s,hs⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans h)
    have hn : s ≠ 0 := fun hz ↦ hp (by rw [hs,hz,mul_zero])
    have hd : s.natDegree < p.natDegree := by
      rw [hs,natDegree_mul X_ne_zero hn,natDegree_X]; omega
    rw [hs,map_mul,aeval_X] at he
    have hz : aeval A s = 0 := by
      ext x
      apply hi
      change (A * (aeval A) s) x = A 0
      rw [he,map_zero]; rfl
    exact remove_zero hi hn hz
  · exact ⟨_,h,he⟩
termination_by p.natDegree

theorem eval_root {K : Type*} [Field K] [Algebra K (Module.End ℂ V)] {p q : K[X]}
    (hp : aeval A p = 0) (hq : p ∣ q^2 - X) :
    aeval A q * aeval A q = A := by
  obtain ⟨u,hu⟩ := hq
  have hh := congrArg (aeval A) hu
  rw [map_sub,map_pow,aeval_X,map_mul,hp,zero_mul,pow_two,sub_eq_zero] at hh
  exact hh

theorem invertible [FiniteDimensional ℂ V] (hi : Function.Injective A) :
    ∃ q : ℂ[X], aeval A q * aeval A q = A := by
  obtain ⟨p,hp,he⟩ := remove_zero hi (minpoly.ne_zero (IsIntegral.of_finite ℂ A)) (minpoly.aeval ℂ A)
  obtain ⟨q,hq⟩ := complex hp
  exact ⟨q,eval_root he hq⟩

theorem eval_commute (hc : ∀ x, T (A x) = A (T x)) (q : ℂ[X]) (x : V) :
    T (aeval A q x) = aeval A q (T x) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,aeval_X_pow,
      Module.End.mul_eq_comp,comp_apply,comp_apply,Module.algebraMap_end_apply,
      Module.algebraMap_end_apply,map_smul]
    exact congrArg (a • ·) (comm_pow (f := T) (fun v ↦ (hc v).symm) n x).symm

theorem eval_adjoint (hb : ∀ x y, B (A x) y = B x (A y)) (q : ℂ[X]) (x y : V) :
    B (aeval A q x) y = B x (aeval A q y) := by
  have hp (n : ℕ) (x y : V) : B ((A^n) x) y = B x ((A^n) y) := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Module.End.mul_eq_comp,comp_apply,hb,ih,
        ← Module.End.mul_eq_comp,← pow_succ',pow_succ,Module.End.mul_eq_comp,comp_apply]
  induction q using Polynomial.induction_on' with
  | add p q h₁ h₂ =>
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,LinearMap.add_apply,map_add,h₁,h₂]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,aeval_X_pow,Module.End.mul_eq_comp,
      comp_apply,comp_apply,Module.algebraMap_end_apply,Module.algebraMap_end_apply,
      BilinForm.smul_left,BilinForm.smul_right,hp]

theorem real_root (hu : IsNilpotent (A-1)) (hj : ∀ x, J (A x) = A (J x)) :
    ∃ q : ℂ[X], aeval A q * aeval A q = A ∧ ∀ x, J (aeval A q x) = aeval A q (J x) := by
  obtain ⟨m,hm⟩ := hu
  obtain ⟨p,hp⟩ := unipotent (K := ℝ) m
  refine ⟨p.map (algebraMap ℝ ℂ),?_,?_⟩
  · rw [aeval_map_algebraMap]
    exact eval_root (by rw [map_pow,map_sub,aeval_X,map_one,hm]) hp
  · intro x
    clear hp
    induction p using Polynomial.induction_on' with
    | add p q h₁ h₂ =>
      rw [Polynomial.map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,h₁,h₂]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
        Polynomial.map_C,map_mul,aeval_C,aeval_X_pow,Module.End.mul_eq_comp,comp_apply,comp_apply,
        Module.algebraMap_end_apply,Module.algebraMap_end_apply,map_smulₛₗ]
      change conj (a : ℂ) • J ((A^n) x) = (a : ℂ) • ((A^n) (J x))
      rw [Complex.conj_ofReal,comm_pow (f := J) (fun v ↦ (hj v).symm)]

end BMSZ.Orbit.SquareRoot
