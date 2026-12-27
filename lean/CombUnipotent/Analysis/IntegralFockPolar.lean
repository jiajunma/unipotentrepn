import CombUnipotent.Analysis.CartanConjugacyKAK

/-! # Holomorphic interpolation of complex compact matrices -/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module Analysis.Polar Analysis.Polar.Conjugacy
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {g : V ≃ₗ[ℂ] V}

theorem compact_of_unitary (hg : g ∈ C.complexK)
    (hu : ∀ x y, C.h (g x) (g y) = C.h x y) : g ∈ C.compactGroup := by
  refine ⟨⟨hg.1,fun x ↦ C.form_ext_right fun y ↦ ?_⟩,hg.2⟩
  obtain ⟨z,rfl⟩ := g.surjective y
  obtain ⟨w,rfl⟩ := L_surj C z
  rw [hg.1,← hg.2]
  exact hu w x

namespace PolarPath

def factor (z : ℂ) (d : ℝ) : ℂ :=
  Complex.exp ((Complex.I*z-1) * (Real.log d:ℂ) / 2)

theorem cancels (z : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r * s = 1) :
    factor z r * factor z s = 1 := by
  rw [factor,factor,← Complex.exp_add,← add_div,← mul_add,← Complex.ofReal_add,
    ← Real.log_mul hr.ne' hs.ne',h,Real.log_one]
  simp

theorem normal (t : ℝ) {r : ℝ} (hr : 0 < r) :
    factor t r * conj (factor t r) * (r:ℂ) = 1 := by
  rw [factor,← Complex.exp_conj,← Complex.exp_add]
  simp only [map_mul,map_div₀,map_sub,map_one,Complex.conj_I,Complex.conj_ofReal,map_ofNat]
  rw [show (Complex.I*t-1) * (Real.log r:ℂ) / 2 + (-Complex.I*t-1) * (Real.log r:ℂ) / 2 =
    -(Real.log r:ℂ) by ring,Complex.exp_neg,← Complex.ofReal_exp,Real.exp_log hr,
    inv_mul_cancel₀ (by exact_mod_cast hr.ne')]

variable [FiniteDimensional ℂ V] (hg : g ∈ C.complexK)

include hg

theorem gram_real (x : V) : g (C.J (gram C g.toLinearMap x)) = C.J (g x) := by
  apply C.form_ext_right
  intro y
  obtain ⟨z,rfl⟩ := g.surjective y
  obtain ⟨w,rfl⟩ := L_surj C z
  rw [hg.1,← hg.2]
  change C.h w (gram C g.toLinearMap x) = C.h (g w) (g x)
  rw [← gram_sym,gram_apply]
  rfl

theorem gram_iso (x y : V) :
    C.B (gram C g.toLinearMap x) (gram C g.toLinearMap y) = C.B x y := by
  apply (starRingEnd ℂ).injective
  rw [← C.B_J,← hg.1,gram_real hg,gram_real hg,C.B_J,hg.1]

theorem gram_grade (x : V) : gram C g.toLinearMap (C.L x) = C.L (gram C g.toLinearMap x) := by
  apply h_ext C
  intro y
  obtain ⟨z,rfl⟩ := L_surj C y
  rw [gram_apply,hL,gram_apply]
  change C.h (g (C.L x)) (g (C.L z)) = C.h (g x) (g z)
  rw [← hg.2,← hg.2,hL]

omit hg

variable (D : Spectrum C g.toLinearMap) (z : ℂ)

def power : Module.End ℂ V := D.b.constr ℂ fun i ↦ factor z (D.d i) • D.b i

theorem basis (i) : power D z (D.b i) = factor z (D.d i) • D.b i := by simp [power]

theorem endpoint (x : V) : power D (-Complex.I) x = x := by
  suffices power D (-Complex.I) = LinearMap.id from DFunLike.congr_fun this x
  apply D.b.ext
  intro i
  simp [basis,factor,Complex.I_mul_I]

include hg

theorem grade (x : V) : power D z (C.L x) = C.L (power D z x) := by
  suffices (power D z).comp C.L = C.L.comp (power D z) from DFunLike.congr_fun this x
  apply D.b.ext
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply,basis,map_smul]
  refine transport_eigen (p := D.d i) D.b (gram C g.toLinearMap) (power D z) (fun j ↦ (D.d j:ℂ))
    (fun j ↦ factor z (D.d j)) D.eigen (basis D z) ?_ ?_
  · intro j h
    rw [Complex.ofReal_injective h]
  rw [gram_grade hg,D.eigen,map_smul]

theorem isometry (x y : V) : C.B (power D z x) (power D z y) = C.B x y := by
  have he (i j) : C.B (power D z (D.b i)) (power D z (D.b j)) = C.B (D.b i) (D.b j) := by
    rw [basis,basis,map_smul C.B,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc]
    by_cases h : C.B (D.b i) (D.b j) = 0
    · rw [h,mul_zero]
    have ht := gram_iso hg (D.b i) (D.b j)
    rw [D.eigen,D.eigen,map_smul C.B,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc] at ht
    have hv : D.d i * D.d j = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul,Complex.ofReal_one]
      exact mul_right_cancel₀ h (ht.trans (one_mul _).symm)
    rw [cancels z (D.pos i) (D.pos j) hv,one_mul]
  have he' (i) (w : V) : C.B (power D z (D.b i)) (power D z w) = C.B (D.b i) w := by
    rw [← D.b.sum_repr w]
    simp only [map_sum,map_smul,he]
  rw [← D.b.sum_repr x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,he']

end PolarPath
end BMSZ.ClassicalSpace
