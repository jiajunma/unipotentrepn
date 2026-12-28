import CombUnipotent.Theory.SiegelGeneratorRows

/-! # Entrywise tangent calculus at an invertible block -/

noncomputable section

namespace BMSZ.Theory.SiegelGraph
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}

variable {M N : ℝ → Matrix ι ι ℂ} {X Y : Matrix ι ι ℂ}

def Tangent (M : ℝ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :=
  ∀ i j, HasDerivAt (fun t ↦ M t i j) (X i j) 0

omit [DecidableEq ι] in
theorem Tangent.mul (h : Tangent M X) (k : Tangent N Y) :
    Tangent (fun t ↦ M t * N t) (X * N 0 + M 0 * Y) := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun r _ ↦ (h i r).fun_mul (k r j)

omit [DecidableEq ι] in
theorem Tangent.right (h : Tangent M X) (U : Matrix ι ι ℂ) :
    Tangent (fun t ↦ M t * U) (X * U) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun r _ ↦ (h i r).mul_const _

omit [Fintype ι] [DecidableEq ι] in
theorem Tangent.unique (h : Tangent M X) (k : Tangent M Y) : X = Y :=
  Matrix.ext fun i j ↦ (h i j).unique (k i j)

theorem differentiable_det (h : ∀ i j, DifferentiableAt ℝ (fun t ↦ M t i j) 0) :
    DifferentiableAt ℝ (fun t ↦ (M t).det) 0 := by
  simp_rw [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  exact (differentiableAt_const _).fun_mul
    (DifferentiableAt.fun_finsetProd fun i _ ↦ h (σ i) i)

theorem Tangent.inverse (h : Tangent M X) (h₀ : M 0 = 1) :
    Tangent (fun t ↦ (M t)⁻¹) (-X) := by
  have hn : (M 0).det ≠ 0 := by rw [h₀,Matrix.det_one]; exact one_ne_zero
  have hd := (Fock.jacobi_one h₀ h).differentiableAt
  have hc (i j : ι) : DifferentiableAt ℝ (fun t ↦ (M t).adjugate i j) 0 := by
    simp_rw [Matrix.adjugate_apply]
    apply differentiable_det
    intro a c
    by_cases he : a = j
    · simp only [Matrix.updateRow_apply,ite_eq_left he]
      exact differentiableAt_const _
    simp only [Matrix.updateRow_apply,ite_eq_right he]
    exact (h _ _).differentiableAt
  let D : Matrix ι ι ℂ := Matrix.of fun i j ↦ deriv (fun t ↦ (M t)⁻¹ i j) 0
  have hi : Tangent (fun t ↦ (M t)⁻¹) D := by
    intro i j
    apply DifferentiableAt.hasDerivAt
    simp only [Matrix.inv_def,Matrix.smul_apply,Ring.inverse_eq_inv,smul_eq_mul]
    exact (hd.inv hn).fun_mul (hc i j)
  have he : ∀ i j, HasDerivAt (fun t ↦ ((M t)⁻¹ * M t) i j) ((0 : Matrix ι ι ℂ) i j) 0 := by
    intro i j
    apply (hasDerivAt_const (0:ℝ) ((1 : Matrix ι ι ℂ) i j)).congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually_ne hn] with t ht
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)]
  have he' := (hi.mul h).unique he
  rw [h₀,inv_one,one_mul,mul_one] at he'
  rwa [← eq_neg_of_add_eq_zero_left he']

end BMSZ.Theory.SiegelGraph
