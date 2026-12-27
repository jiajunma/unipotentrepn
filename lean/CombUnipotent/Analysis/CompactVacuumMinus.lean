import CombUnipotent.Analysis.CompactVacuumPhase

/-! # Picking a homogeneous line in a compact minus eigenspace -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}

namespace Inactive
open Polar.Conjugacy Module
open scoped ComplexConjugate


variable {x y : V} {u : ℂ}

theorem scale_unit (C : ClassicalSpace V) (hx : x ≠ 0) :
    ∃ z : ℂ, conj z = z ∧ C.h (z • x) (z • x) = 1 := by
  let r := Real.sqrt (C.h x x).re
  have hr : 0 < r := Real.sqrt_pos.mpr (C.h_pos hx)
  have e : C.h x x = (r:ℂ) * r := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (C.h_pos hx).le]
    have h := congrArg Complex.im (C.h_conj x x)
    rw [Complex.conj_im] at h
    apply Complex.ext <;> simp
    linarith
  refine ⟨(r:ℂ)⁻¹,by simp,?_⟩
  have hne : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [hsmul,hsmul',map_inv₀,Complex.conj_ofReal,e,inv_mul_cancel_left₀ hne,inv_mul_cancel₀ hne]

theorem unit_ne (h : C.h x x = 1) : x ≠ 0 := by
  rintro rfl
  simp [ClassicalSpace.h] at h

theorem grade_minus (a : C.realGroup) (ha : a.val ∈ C.compactGroup) (hd : C.d = 1)
    (hn : ¬ Function.Injective (shift a)) :
    ∃ (x : V) (u : ℂ), x ≠ 0 ∧ (u = 1 ∨ u = -1) ∧ C.L x = u • x ∧ shift a x = 0 := by
  obtain ⟨v,hv,h⟩ : ∃ v, v ≠ 0 ∧ shift a v = 0 := by
    by_contra! h
    exact hn (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
      (fun v hv ↦ by_contra (fun he ↦ h v he hv))))
  by_cases he : C.L v = v
  · exact ⟨v,1,hv,Or.inl rfl,by rw [he,one_smul],h⟩
  refine ⟨C.L v - v,-1,sub_ne_zero.mpr he,Or.inr rfl,?_,?_⟩
  · rw [map_sub,C.L_sq,hd,one_smul,neg_one_smul,neg_sub]
  rw [map_sub,(compatible_shift a ha).grade,h,map_zero,sub_zero]

theorem real_scale (hd : C.d = 1) (he : C.ε = 1) (p : End ℂ V)
    (hp : ∀ v, p (C.J v) = C.J (p v)) (hx : x ≠ 0)
    (h : p x = 0) (hu : conj u = u) (hl : C.L x = u • x) :
    ∃ y, y ≠ 0 ∧ C.J y = y ∧ C.L y = u • y ∧ p y = 0 := by
  have hj : C.J (C.J x) = x := by rw [C.J_sq,hd,he,mul_one,one_smul]
  have hlj : C.L (C.J x) = u • C.J x := by rw [← C.comm,hl,map_smulₛₗ,hu]
  by_cases hh : x + C.J x = 0
  · have hj' : C.J x = -x := eq_neg_of_add_eq_zero_right hh
    refine ⟨Complex.I • x,smul_ne_zero Complex.I_ne_zero hx,?_,?_,?_⟩
    · rw [map_smulₛₗ,Complex.conj_I,hj',neg_smul,smul_neg,neg_neg]
    · rw [map_smul,hl,smul_comm]
    · rw [map_smul,h,smul_zero]
  refine ⟨x+C.J x,hh,?_,?_,?_⟩
  · rw [map_add,hj,add_comm]
  · rw [map_add,hl,hlj,smul_add]
  rw [map_add,hp,h,map_zero,add_zero]

theorem quaternionic_orth (hd : C.d = 1) (he : C.ε = -1) (x : V) :
    C.h x (C.J x) = 0 := by
  have h := hJ C (C.J x) x
  rw [C.J_sq,he,hd,mul_one,neg_one_smul,C.h_conj] at h
  have e : C.h (-x) (C.J x) = -C.h x (C.J x) := by simp [ClassicalSpace.h]
  rw [e] at h
  exact neg_eq_self.mp h

theorem compact_minus (a : C.realGroup) {v : V} (hv : shift a v = 0) :
    a.val v = -v :=
  eq_neg_of_add_eq_zero_right (show v + a.val v = 0 from hv)

end Inactive
end BMSZ.Analysis.Symplectic.Two
