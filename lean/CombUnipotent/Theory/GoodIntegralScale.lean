import CombUnipotent.Theory.GoodIntegralBarChart

/-! # The positive scalar comparing two admissible metrics -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

open IntegralChange

variable {S A : Stage} {n : ℕ} {X Y : Smooth S}

def pull (w : Witness Y) (i : X.E ≃L[ℂ] Y.E)
    (h : ∀ g x, i (X.π g x) = Y.π g (i x)) : Witness X where
  U := w.U
  pair := w.pair.comp i.toLinearMap
  dual := w.dual
  paired := pull_paired (q := i.toContinuousLinearMap) w.paired i.injective i.surjective h
  conjugation := w.conjugation.comp i.toContinuousLinearMap
  dense := w.dense.comp i.surjective.denseRange w.conjugation.continuous
  form := pull_unitary (q := i.toContinuousLinearMap) w.form i.injective h
  bound := pull_bound (q := i.toContinuousLinearMap) w.bound h

theorem diagonal_real (v : Witness X) (x : X.E) :
    ((metric v x x).re : ℂ) = metric v x x :=
  Complex.conj_eq_iff_re.mp (v.form.hermitian x x)

theorem proportional (v w : Witness X) (hu : UniqueMetric X) (hn : Nontrivial X.E) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, metric w x y = (r : ℂ) * metric v x y := by
  obtain ⟨z,_,h⟩ := hu v w
  change ∀ x y, metric w x y = z * metric v x y at h
  obtain ⟨x,hx⟩ := exists_ne (0 : X.E)
  have hv : 0 < (metric v x x).re := v.form.positive x hx
  have hw : 0 < (metric w x x).re := w.form.positive x hx
  have he : metric v x x ≠ 0 := by
    intro e
    rw [e] at hv
    exact lt_irrefl (0 : ℝ) hv
  refine ⟨_,div_pos hw hv,?_⟩
  intro a b
  rw [Complex.ofReal_div,diagonal_real,diagonal_real,h x x,mul_div_cancel_right₀ _ he,h a b]

theorem scalar_normalization (r : ℝ) (hr : 0 < r) :
    ∃ c : ℂ, c ≠ 0 ∧ conj c * c * (r : ℂ) = 1 := by
  have h : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  refine ⟨((Real.sqrt r : ℂ))⁻¹,inv_ne_zero (Complex.ofReal_ne_zero.mpr h),?_⟩
  rw [map_inv₀,Complex.conj_ofReal,← mul_inv,← sq,← Complex.ofReal_pow,Real.sq_sqrt hr.le]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')

def rescale {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [ContinuousConstSMul ℂ F]
    (c : ℂ) (hc : c ≠ 0) (i : E ≃L[ℂ] F) : E ≃L[ℂ] F :=
  i.trans ⟨LinearEquiv.smulOfUnit (Units.mk0 c hc),
    continuous_const_smul c,continuous_const_smul c⁻¹⟩

end BMSZ.Theory.GoodIntegral
