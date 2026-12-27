import CombUnipotent.Analysis.AveragedQuotient

/-! # The outer pairing in both orders of Proposition 7.4 -/

noncomputable section
namespace BMSZ.Analysis.Averages
open MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
variable {A : H × G → Pairing E U} {B : H × G → Pairing F V}
  {a b : H × G → ℝ} {P : Controlled A a} {Q : Controlled B b}
  (I : Averages dg P Q) {e : H} (L : Move A e) (R : Move B e)
variable {J Z : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace J] [TopologicalSpace Z]
  {C : H → Pairing J Z} {d : H → ℝ} (D : Controlled C d)

/-- The second lift pairs the first radical quotient with the remaining model. -/
abbrev OuterLeft (dh : Measure H) :=
  MatrixIntegral dh (I.reduced L R) C (tensorGauge (I.continuous_left e) D.hp)
    (tensorGauge (I.continuous_right e) D.hr) (∫ h, marginal dg a b h * d h ∂dh)

/-- In the other order the remaining representation is the first tensor factor. -/
abbrev OuterRight (dh : Measure H) :=
  MatrixIntegral dh C (I.reduced L R) (tensorGauge D.hp (I.continuous_left e))
    (tensorGauge D.hr (I.continuous_right e)) (∫ h, d h * marginal dg a b h ∂dh)

theorem outer_left_exists [SFinite dg]
    (hi : Integrable (fun z ↦ a z * b z * d z.1) (dh.prod dg)) :
    Nonempty (I.OuterLeft L R D dh) := by
  apply matrix_integral_of_integrable (I.continuous_left e) D.hp (I.continuous_right e) D.hr
    (I.reduced_bound L R) D.bound (fun _ ↦ mul_nonneg (nonneg dg P Q _) (D.nonneg _))
  · exact fun x y u v ↦ (I.reduced_measurable L R dh x u).mul (D.meas y v).aestronglyMeasurable
  · exact marginal_integrable hi

theorem outer_right_exists [SFinite dg]
    (hi : Integrable (fun z ↦ a z * b z * d z.1) (dh.prod dg)) :
    Nonempty (I.OuterRight L R D dh) := by
  apply matrix_integral_of_integrable D.hp (I.continuous_left e) D.hr (I.continuous_right e)
    D.bound (I.reduced_bound L R) (fun _ ↦ mul_nonneg (D.nonneg _) (nonneg dg P Q _))
  · exact fun x y u v ↦ (D.meas x u).aestronglyMeasurable.mul (I.reduced_measurable L R dh y v)
  · simpa only [mul_comm (d _)] using marginal_integrable hi

/-- Exact pure tensor formula for the iterated integral. -/
theorem outer_left_formula (O : I.OuterLeft L R D dh) (x y j u v z) :
    O.form (pureTensor (I.proj e (pureTensor x y)) j)
      (pureTensor (I.projDual e (pureTensor u v)) z) =
    ∫ h, ∫ g, A (h,g) x u * B (h,g) y v * C h j z ∂dg ∂dh := by
  rw [O.formula]
  simp_rw [I.reduced_formula, integral_mul_const]

theorem outer_right_formula (O : I.OuterRight L R D dh) (j x y z u v) :
    O.form (pureTensor j (I.proj e (pureTensor x y)))
      (pureTensor z (I.projDual e (pureTensor u v))) =
    ∫ h, ∫ g, C h j z * (A (h,g) x u * B (h,g) y v) ∂dg ∂dh := by
  rw [O.formula]
  simp_rw [I.reduced_formula, integral_const_mul]

end BMSZ.Analysis.Averages
