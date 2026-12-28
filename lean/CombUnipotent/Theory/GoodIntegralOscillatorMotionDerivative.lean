import CombUnipotent.Theory.GoodIntegralOscillatorMotionLinear

/-! # A polynomial action has algebraic first derivatives -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Motion

variable {ι : Type} [Fintype ι]

variable {A : ℝ → ι → ι → ℂ} {H : ι → ι → ℂ}
  (h : start A) (d : tangent A H)
include h d

theorem derivative (p : Poly ι) (f : Poly ι →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t ↦ f (apply (A t) p)) (f (field H p)) 0 := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C c =>
    simpa [apply,field] using hasDerivAt_const (𝕜 := ℝ) 0 (f (C c))
  | add p q hp hq =>
    simp only [map_add,Skew.Compact.Casimir.sum_fields]
    exact (hp f).fun_add (hq f)
  | mul_X p j hp =>
    have he (t) : apply (A t) (X j) = coordinate (A t) j := aeval_X _ _
    have hd (i : ι) : HasDerivAt (fun t ↦ A t i j * f (apply (A t) p * X i))
        (H i j * f (p * X i) + A 0 i j * f (field H p * X i)) 0 := by
      have hd := (d i j).fun_mul (hp (f.comp ((LinearMap.mul ℂ (Poly ι)).flip (X i))))
      rw [identity h] at hd
      exact hd
    simp only [map_mul,he,product,field_product,variable_field,map_add]
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hd i)
    rw [Finset.sum_add_distrib,← product f (A 0),← he,identity h] at hs
    rw [add_comm]
    exact hs

theorem stable {U : Submodule ℂ (Poly ι)} {p : Poly ι}
    (hv : ∀ t, apply (A t) p ∈ U) : field H p ∈ U := by
  apply (Submodule.Quotient.mk_eq_zero U).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  have hd := derivative h d p (f.comp U.mkQ)
  have he (t) : f.comp U.mkQ (apply (A t) p) = 0 := by
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero U).mpr (hv t)]
    exact map_zero _
  simp_rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

end Motion
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
