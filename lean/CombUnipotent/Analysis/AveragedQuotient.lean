import CombUnipotent.Analysis.AveragedFamily

/-! # The averaged family on the quotient and its second-step measure bound -/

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

abbrev Left (e : H) := CompletedTensor E F ⧸ (I.form e).ker
abbrev Right (e : H) := CompletedTensor U V ⧸ (I.form e).flip.ker

def proj (e : H) : CompletedTensor E F →L[ℂ] I.Left e := (I.form e).ker.mkQL
def projDual (e : H) : CompletedTensor U V →L[ℂ] I.Right e := (I.form e).flip.ker.mkQL

include L R in
theorem left_ker (h) : (I.form e).ker ≤ (I.form h).ker := by
  intro x hx
  exact LinearMap.ext fun y ↦ (I.translate_right L R h x y).trans
    (congrArg (fun f : CompletedTensor U V →ₗ[ℂ] ℂ ↦ f _) (show I.form e x = 0 from hx))

include L R in
theorem right_ker (h) : (I.form e).flip.ker ≤ (I.form h).flip.ker := by
  intro y hy
  exact LinearMap.ext fun x ↦ (I.translate_left L R h x y).trans
    (congrArg (fun f : CompletedTensor E F →ₗ[ℂ] ℂ ↦ f _) (show (I.form e).flip y = 0 from hy))

/-- Coefficients of the first lift, with one fixed pair of radicals. -/
def reduced (h : H) : Pairing (I.Left e) (I.Right e) :=
  (I.form h).liftQ₂ _ _ (I.left_ker L R h) (I.right_ker L R h)

theorem reduced_mk (h x y) :
    I.reduced L R h (I.proj e x) (I.projDual e y) = I.form h x y := rfl

theorem reduced_formula (h x y u v) :
    I.reduced L R h (I.proj e (pureTensor x y)) (I.projDual e (pureTensor u v)) =
      ∫ g, A (h,g) x u * B (h,g) y v ∂dg :=
  I.formula _ _ _ _ _

theorem adjoint (h : H) : Pairing.Adjoint (I.form e)
    (CompletedTensor.map (L.left h) (R.left h)).toLinearMap
    (CompletedTensor.map (L.right h) (R.right h)).toLinearMap :=
  fun z w ↦ (I.translate_left L R h z w).symm.trans (I.translate_right L R h z w)

theorem reduced_is_translate (h z w) :
    I.reduced L R h z w = Pairing.reduce (I.form e) ((I.adjoint L R h).action z) w := by
  obtain ⟨x, rfl⟩ := (I.form e).ker.mkQ_surjective z
  obtain ⟨y, rfl⟩ := (I.form e).flip.ker.mkQ_surjective w
  exact I.translate_left L R h x y

def leftGauge (e : H) : Seminorm ℂ (I.Left e) :=
  quotientGauge (I.form e).ker (tensorGauge P.hp Q.hp)

def rightGauge (e : H) : Seminorm ℂ (I.Right e) :=
  quotientGauge (I.form e).flip.ker (tensorGauge P.hr Q.hr)

theorem continuous_left (e) : Continuous (I.leftGauge e) :=
  continuous_quotientGauge _ (continuous_tensorGauge P.hp Q.hp)

theorem continuous_right (e) : Continuous (I.rightGauge e) :=
  continuous_quotientGauge _ (continuous_tensorGauge P.hr Q.hr)

def marginal (dg : Measure G) (a b : H × G → ℝ) (h : H) :=
  ∫ g, a (h,g) * b (h,g) ∂dg

theorem nonneg (dg : Measure G) (P : Controlled A a) (Q : Controlled B b) (h : H) :
    0 ≤ marginal dg a b h :=
  integral_nonneg fun _ ↦ mul_nonneg (P.nonneg _) (Q.nonneg _)

theorem reduced_bound : CoeffBound (I.reduced L R) (I.leftGauge e) (I.rightGauge e)
    (marginal dg a b) := by
  intro h z w
  rw [mul_comm _ (marginal ..), ← mul_assoc]
  exact quotient_bound (I.reduced L R h) (nonneg dg P Q h) (I.estimate h) z w

theorem reduced_measurable [SFinite dg] (dh : Measure H) (z w) :
    AEStronglyMeasurable (fun h ↦ I.reduced L R h z w) dh := by
  obtain ⟨x, rfl⟩ := (I.form e).ker.mkQ_surjective z
  obtain ⟨y, rfl⟩ := (I.form e).flip.ker.mkQ_surjective w
  exact I.measurable dh x y

/-- The scalar product-measure estimate supplies the outer integrable bound. -/
theorem marginal_integrable [SFinite dg] {d : H → ℝ}
    (hi : Integrable (fun z ↦ a z * b z * d z.1) (dh.prod dg)) :
    Integrable (fun h ↦ marginal dg a b h * d h) dh := by
  simpa only [marginal, integral_mul_const] using hi.integral_prod_left

end BMSZ.Analysis.Averages
