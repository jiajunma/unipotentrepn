import CombUnipotent.Theory.GoodIntegralFiniteRows

/-! # Propagation of a source error over a compact Cartan ball -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

variable (M : LiftPlan) {xs : DualPart} {n : ℕ} (p : Paint (n :: xs))
  (f : (M.obj p.tail).G → ℂ) (y v : Model (M.next p).l)

def propagation (r : ℝ) : ℝ :=
  (‖wave y‖ * ‖wave v‖) * (M.obj p.tail).dg.real (ball (M.obj p.tail) r)

theorem propagation_nonneg (r : ℝ) : 0 ≤ propagation M p y v r :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) measureReal_nonneg

theorem factor_difference (k : (M.obj p.tail).G → ℂ)
    (h : (M.obj p).G) (g : (M.obj p.tail).G) :
    ‖factor M p f h y v g - factor M p k h y v g‖ ≤
      ‖f g - k g‖ * (‖wave y‖ * ‖wave v‖) := by
  rw [factor,factor,← sub_mul,← mul_sub,norm_mul,norm_mul,(M.next p).before.unit,one_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← (M.next p).Ω.wave_coeff,Positive.coeff]
  exact (norm_inner_le_norm _ _).trans (by rw [LinearIsometryEquiv.norm_map])

theorem stability (k : (M.obj p.tail).G → ℂ) (r : ℝ)
    (hf : Continuous f) (hk : Continuous k) {δ : ℝ}
    (hδ : ∀ g ∈ ball (M.obj p.tail) r, ‖f g - k g‖ ≤ δ) (h : (M.obj p).G) :
    ‖finiteRow M p f y v r h - finiteRow M p k y v r h‖ ≤ δ * propagation M p y v r := by
  rw [finiteRow,finiteRow,← mul_sub,norm_mul,(M.next p).after.unit,one_mul,cut,cut,
    ← integral_sub (factor_integrable M p f y v r hf h) (factor_integrable M p k y v r hk h),
    propagation,← mul_assoc]
  apply norm_setIntegral_le_of_norm_le_const (compact_ball _ _).measure_lt_top
  intro g hg
  exact (factor_difference M p f y v k h g).trans
    (mul_le_mul_of_nonneg_right (hδ g hg) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

end BMSZ.Theory.GoodIntegral
