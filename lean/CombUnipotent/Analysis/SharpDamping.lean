import CombUnipotent.Analysis.CartanJacobianSectionChamber

/-! # The normalized Cartan Jacobian increases along chamber translations -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

open Finset

def factor (x : ℝ) := sinh x / exp x

theorem factor_eq (x : ℝ) : factor x = (1 - exp (-2*x)) / 2 := by
  rw [show -2*x = -x-x by ring,exp_sub,factor,sinh_eq]
  field_simp

theorem factor_mono : StrictMono factor := by
  intro x y h
  rw [factor_eq,factor_eq]
  have e : exp (-2*y) < exp (-2*x) := Real.exp_lt_exp.mpr (by linarith)
  linarith

theorem factor_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ factor x := by
  simpa [factor] using factor_mono.monotone h

theorem factor_pos {x : ℝ} (h : 0 < x) : 0 < factor x := by
  simpa [factor] using factor_mono h

theorem factor_le (x : ℝ) : factor x ≤ 1 := by
  rw [factor_eq]
  linarith [exp_pos (-2*x)]

variable {S : Signature} {x y : Coord S.rank}

def jac (S : Signature) : Coord S.rank → ℝ :=
  (ordered S).indicator (S.rootProd factor)

theorem product_eq (S : Signature) (x : Coord S.rank) :
    S.rootProd factor x = S.rootProd sinh x / exp (S.rootSum x) := by
  rw [← S.exp_product]
  simp only [Signature.rootProd,factor,div_pow,div_mul_div_comm,prod_div_distrib]

theorem jac_eq (S : Signature) (x : Coord S.rank) (C : ℝ) :
    S.restricted (ordered S) C x = C * exp (2 * rho S.kind.alpha S.kind.beta
      (S.kind.nu S.dim) x) * jac S x := by
  by_cases h : x ∈ ordered S
  · rw [Signature.restricted,jac,Set.indicator_of_mem h,Set.indicator_of_mem h,product_eq,
      S.sum_eq x (ordered_subset S h)]
    field_simp
  · simp [Signature.restricted,jac,Set.indicator_of_notMem h]

theorem jac_measurable (S : Signature) : Measurable (jac S) := by
  have hc : Continuous (S.rootProd factor) := by
    unfold Signature.rootProd
    simp only [factor_eq]
    fun_prop
  exact hc.measurable.indicator (ordered_closed S).measurableSet

theorem jac_nonneg (S : Signature) (x : Coord S.rank) : 0 ≤ jac S x := by
  have h := (S.restrictedDensity (ordered_subset S) (show (0:ℝ) < 1 by norm_num)).nonneg x
  rw [jac_eq] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

theorem jac_le (S : Signature) (x : Coord S.rank) : jac S x ≤ 1 := by
  have h := (S.restrictedDensity (ordered_subset S) (show (0:ℝ) < 1 by norm_num)).upper x
  rw [jac_eq] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 1 * exp
    (2 * rho S.kind.alpha S.kind.beta (S.kind.nu S.dim) x))).mp (by simpa [Signature.restrictedDensity] using h)

end BMSZ.Analysis.Sharp
