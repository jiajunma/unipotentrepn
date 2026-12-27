import CombUnipotent.Analysis.LiftGrowth

/-!
# Families of first-step integrals for Proposition 7.4

The two group variables have different roles. We integrate over the second
one while retaining measurability in the first, for arbitrary completed
tensor vectors. Both orders use the same construction.
-/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory UniformSpace

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]

/-- A measurable family of coefficients and fixed continuous seminorms. -/
structure Controlled (A : H → Pairing E U) (a : H → ℝ) where
  p : Seminorm ℂ E
  r : Seminorm ℂ U
  hp : Continuous p
  hr : Continuous r
  nonneg : ∀ h, 0 ≤ a h
  bound : CoeffBound A p r a
  meas : ∀ x u, Measurable fun h ↦ A h x u

namespace Controlled
variable {A : H → Pairing E U} {a : H → ℝ}

def along (P : Controlled A a) {f : G → H} (hf : Measurable f) :
    Controlled (A ∘ f) (a ∘ f) :=
  ⟨P.p, P.r, P.hp, P.hr, fun _ ↦ P.nonneg _, fun _ ↦ P.bound _, fun x u ↦ (P.meas x u).comp hf⟩

end Controlled

variable {A : H × G → Pairing E U} {B : H × G → Pairing F V}
  {a b : H × G → ℝ}

/-- A translation of the parameter is an operator in either slot.
The right slot includes the inverse on the contragredient. -/
structure Move (A : H × G → Pairing E U) (e : H) where
  left : H → E →L[ℂ] E
  right : H → U →L[ℂ] U
  first : ∀ h g x u, A (h,g) x u = A (e,g) (left h x) u
  second : ∀ h g x u, A (h,g) x u = A (e,g) x (right h u)

def Move.const (A : G → Pairing E U) (e : H) : Move (A ∘ Prod.snd) e :=
  ⟨fun _ ↦ .id _ _, fun _ ↦ .id _ _, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- Form the parametrized first pairing, without choosing any representatives
of its radical quotients. -/
structure Averages (dg : Measure G) (P : Controlled A a) (Q : Controlled B b) where
  step : ∀ h, MatrixIntegral dg (fun g ↦ A (h,g)) (fun g ↦ B (h,g))
    (tensorGauge P.hp Q.hp) (tensorGauge P.hr Q.hr) (∫ g, a (h,g) * b (h,g) ∂dg)

namespace Averages
variable {P : Controlled A a} {Q : Controlled B b}

theorem exists_of_slices (P : Controlled A a) (Q : Controlled B b)
    (hi : ∀ h, Integrable (fun g ↦ a (h,g) * b (h,g)) dg) :
    Nonempty (Averages dg P Q) := by
  have step (h : H) := matrix_integral_of_integrable (dg := dg) P.hp Q.hp P.hr Q.hr
    (A := fun g ↦ A (h,g)) (B := fun g ↦ B (h,g))
    (a := fun g ↦ a (h,g)) (b := fun g ↦ b (h,g))
    (fun g ↦ P.bound (h,g)) (fun g ↦ Q.bound (h,g))
    (fun g ↦ mul_nonneg (P.nonneg _) (Q.nonneg _))
    (fun x y u v ↦ (((P.meas x u).mul (Q.meas y v)).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (hi h)
  exact ⟨⟨fun h ↦ Classical.choice (step h)⟩⟩

variable (I : Averages dg P Q)

def form (h : H) := (I.step h).form

theorem formula (h x y u v) :
    I.form h (pureTensor x y) (pureTensor u v) =
      ∫ g, A (h,g) x u * B (h,g) y v ∂dg := (I.step h).formula x y u v

theorem continuous (h) :
    Continuous fun z : CompletedTensor E F × CompletedTensor U V ↦ I.form h z.1 z.2 :=
  (I.step h).continuous_form

theorem estimate (h z w) : ‖I.form h z w‖ ≤
    (∫ g, a (h,g) * b (h,g) ∂dg) * tensorGauge P.hp Q.hp z * tensorGauge P.hr Q.hr w :=
  (I.step h).estimate z w

theorem measurable [SFinite dg] (dh : Measure H) (z w) :
    AEStronglyMeasurable (fun h ↦ I.form h z w) dh := by
  let j := (Completion.toComplL : Projective E F →L[ℂ] CompletedTensor E F)
  let k := (Completion.toComplL : Projective U V →L[ℂ] CompletedTensor U V)
  let L := fun h ↦ (((I.form h).comp j.toLinearMap).flip.comp k.toLinearMap).flip
  refine pairing_measurable Completion.denseRange_coe Completion.denseRange_coe
    (continuous_tensorGauge P.hp Q.hp) (continuous_tensorGauge P.hr Q.hr) I.form
    (fun _ ↦ integral_nonneg (fun _ ↦ mul_nonneg (P.nonneg _) (Q.nonneg _))) I.estimate ?_ z w
  apply tensor_measurable L
  intro x y u v
  change AEStronglyMeasurable (fun h ↦ I.form h (pureTensor x y) (pureTensor u v)) dh
  simp_rw [I.formula]
  exact ((P.meas x u).mul (Q.meas y v)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

variable {e : H} (L : Move A e) (R : Move B e)

theorem translate_left (h z w) :
    I.form h z w = I.form e (CompletedTensor.map (L.left h) (R.left h) z) w := by
  have he := tensor_transport (I.form e) (I.form h) (I.continuous e) (I.continuous h)
    (L.left h) (R.left h) (ContinuousLinearMap.id ℂ U) (ContinuousLinearMap.id ℂ V)
    (fun x y u v ↦ by
      simp only [I.formula, ContinuousLinearMap.id_apply]
      simp_rw [← L.first h, ← R.first h])
  rw [CompletedTensor.map_id] at he
  exact (he z w).symm

theorem translate_right (h z w) :
    I.form h z w = I.form e z (CompletedTensor.map (L.right h) (R.right h) w) := by
  have he := tensor_transport (I.form e) (I.form h) (I.continuous e) (I.continuous h)
    (ContinuousLinearMap.id ℂ E) (ContinuousLinearMap.id ℂ F) (L.right h) (R.right h)
    (fun x y u v ↦ by
      simp only [I.formula, ContinuousLinearMap.id_apply]
      simp_rw [← L.second h, ← R.second h])
  rw [CompletedTensor.map_id] at he
  exact (he z w).symm

end Averages
end BMSZ.Analysis
