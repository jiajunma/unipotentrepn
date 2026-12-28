import CombUnipotent.Theory.GoodIntegralOscillatorOrbital

/-! # Absolute control and symmetry of the two weighted kernels -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Orbital
variable {G X : Type} [Group G] [MeasurableSpace G] [MeasurableSpace X]
  {dg : Measure G} {dx : Measure X} {f : G → X → ℂ}

variable (M : Motion dx f) [SFinite dg]

def left (dg : Measure G) (f : G → X → ℂ) (g : G) (x : X) :=
  phase dg f x * (‖f g x‖ : ℂ) * conj (f 1 x)

def right (dg : Measure G) (f : G → X → ℂ) (g : G) (x : X) :=
  phase dg f x * (‖f 1 x‖ : ℂ) * conj (f g x)

def absolute (dg : Measure G) (dx : Measure X) (f : G → X → ℂ) :=
  Integrable (fun z : G × X ↦ ‖f z.1 z.2‖ * ‖f 1 z.2‖) (dg.prod dx)

include M

theorem Motion.one : Measurable fun x ↦ f 1 x :=
  M.jointly.comp (measurable_const.prodMk measurable_id)

omit [SFinite dg] in
theorem raw_integrable (h : absolute dg dx f) :
    Integrable (Function.uncurry (fun g x ↦ f g x * conj (f 1 x))) (dg.prod dx) := by
  refine Integrable.mono' h
    (M.jointly.mul (Complex.continuous_conj.measurable.comp (M.one.comp
        measurable_snd))).aestronglyMeasurable ?_
  filter_upwards with z
  simp [Function.uncurry]

theorem left_integrable (h : absolute dg dx f) :
    Integrable (Function.uncurry (left dg f)) (dg.prod dx) := by
  have hm : Measurable (fun z : G × X ↦ phase dg f z.2) :=
    (measurable (dg := dg) M.jointly).comp measurable_snd
  refine Integrable.mono' h
    ((hm.mul (Complex.measurable_ofReal.comp M.jointly.norm)).mul
      (Complex.continuous_conj.measurable.comp (M.one.comp
        measurable_snd))).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [Function.uncurry,left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_norm,RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (bounded _))
    (norm_nonneg _)

theorem right_integrable (h : absolute dg dx f) :
    Integrable (Function.uncurry (right dg f)) (dg.prod dx) := by
  have hm : Measurable (fun z : G × X ↦ phase dg f z.2) :=
    (measurable (dg := dg) M.jointly).comp measurable_snd
  refine Integrable.mono' h
    ((hm.mul (Complex.measurable_ofReal.comp (M.one.comp measurable_snd).norm)).mul
      (Complex.continuous_conj.measurable.comp M.jointly)).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [Function.uncurry,right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_norm,RCLike.norm_conj]
  rw [mul_comm ‖f z.1 z.2‖]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (bounded _))
    (norm_nonneg _)

omit [SFinite dg] in
theorem exchange [MeasurableMul G] [dg.IsMulLeftInvariant] (g : G) :
    (∫ x, left dg f g x ∂dx) = ∫ x, right dg f g⁻¹ x ∂dx := by
  rw [← M.preserves g⁻¹ (left dg f g)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ ?_
  change left dg f g (M.p g⁻¹ x) = right dg f g⁻¹ x
  rw [left,phase_eq _ _ _ (fun t ↦ M.translate g⁻¹ t x),M.translate,M.translate,
    inv_mul_cancel,mul_one,right]

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
