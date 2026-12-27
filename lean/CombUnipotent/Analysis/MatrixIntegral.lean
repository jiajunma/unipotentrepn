import CombUnipotent.Analysis.TensorIntegral
import CombUnipotent.Analysis.Double

/-! # From two matrix coefficients to a continuous four-linear integral -/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory Real

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {G : Type*} [MeasurableSpace G] {dg : Measure G}
  {p : Seminorm ℂ E} {q : Seminorm ℂ F} {r : Seminorm ℂ U} {s : Seminorm ℂ V}

/-- Paper Definition 6.5, vector part with a fixed scalar majorant. -/
def CoeffBound (A : G → Pairing E U) (p : Seminorm ℂ E) (r : Seminorm ℂ U)
    (a : G → ℝ) : Prop := ∀ g x u, ‖A g x u‖ ≤ p x * r u * a g

omit [MeasurableSpace G] in
/-- Combining two estimates requires no invariance of the individual vectors. -/
theorem CoeffBound.mul {A : G → Pairing E U} {B : G → Pairing F V} {a b : G → ℝ}
    (ha : CoeffBound A p r a) (hb : CoeffBound B q s b)
    (g x y u v) : ‖A g x u * B g y v‖ ≤ (a g * b g) * (p x * q y) * (r u * s v) := by
  rw [norm_mul]
  exact (mul_le_mul (ha g x u) (hb g y v) (norm_nonneg _) ((norm_nonneg _).trans
    (ha g x u))).trans_eq (by ring)

variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]

/-- The completed integral data. The integrated bound uses one pair of
seminorms independent of the vectors. -/
structure MatrixIntegral (dg : Measure G) (A : G → Pairing E U) (B : G → Pairing F V)
    (P : Seminorm ℂ (CompletedTensor E F)) (Q : Seminorm ℂ (CompletedTensor U V)) (C : ℝ) where
  integrand : G → Pairing (CompletedTensor E F) (CompletedTensor U V)
  pure : ∀ g x y u v, integrand g (pureTensor x y) (pureTensor u v) = A g x u * B g y v
  cont : ∀ g, Continuous fun z : CompletedTensor E F × CompletedTensor U V ↦
    integrand g z.1 z.2
  absolute : ∀ x y, Integrable (fun g ↦ integrand g x y) dg
  bound : ∀ x y, (∫ g, ‖integrand g x y‖ ∂dg) ≤ C * P x * Q y
  left : Continuous P
  right : Continuous Q

namespace MatrixIntegral

variable {A : G → Pairing E U} {B : G → Pairing F V}
  {P : Seminorm ℂ (CompletedTensor E F)} {Q : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ} (I : MatrixIntegral dg A B P Q C)

def form : Pairing (CompletedTensor E F) (CompletedTensor U V) :=
  integratePair I.integrand I.absolute

theorem formula (x y u v) :
    I.form (pureTensor x y) (pureTensor u v) = ∫ g, A g x u * B g y v ∂dg := by
  simp only [form, integratePair_apply, I.pure]

include I in
theorem integrable (x y u v) : Integrable (fun g ↦ A g x u * B g y v) dg := by
  simpa only [I.pure] using I.absolute (pureTensor x y) (pureTensor u v)

theorem estimate (x y) : ‖I.form x y‖ ≤ C * P x * Q y :=
  (norm_integral_le_integral_norm _).trans (I.bound x y)

theorem continuous_form :
    Continuous fun z : CompletedTensor E F × CompletedTensor U V ↦ I.form z.1 z.2 :=
  pairing_continuous _ I.left I.right I.estimate

theorem unique (D : Pairing (CompletedTensor E F) (CompletedTensor U V))
    (hD : Continuous fun z : CompletedTensor E F × CompletedTensor U V ↦ D z.1 z.2)
    (hd : ∀ x y u v, D (pureTensor x y) (pureTensor u v) = ∫ g, A g x u * B g y v ∂dg) :
    D = I.form :=
  tensor_ext D I.form hD I.continuous_form fun x y u v ↦
    (hd x y u v).trans (I.formula x y u v).symm

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
  [IsTopologicalAddGroup U] [IsTopologicalAddGroup V]

include I in
/-- Joint continuity of (6.7) and (7.3), with the exact grouping of their variables. -/
theorem continuous_four :
    Continuous fun z : (E × F) × U × V ↦ ∫ g, A g z.1.1 z.2.1 * B g z.1.2 z.2.2 ∂dg := by
  simp_rw [← I.formula]
  exact I.continuous_form.comp ((continuous_pureTensor.comp continuous_fst).prodMk
    (continuous_pureTensor.comp continuous_snd))

end MatrixIntegral

/-- An absolute estimate on scalar integrals suffices even when the chosen
majorant is not measurable on the group. -/
theorem matrix_integral {A : G → Pairing E U} {B : G → Pairing F V} {a b : G → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hs : Continuous s)
    (ha : CoeffBound A p r a) (hb : CoeffBound B q s b)
    (hn : ∀ g, 0 ≤ a g * b g)
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg)
    {C : ℝ} (hi : ∀ (k : ℝ), 0 ≤ k → ∀ f : G → ℂ, AEStronglyMeasurable f dg →
      (∀ g, ‖f g‖ ≤ (a g * b g) * k) → Integrable f dg ∧ (∫ g, ‖f g‖ ∂dg) ≤ k * C) :
    Nonempty (MatrixIntegral dg A B (tensorGauge hp hq) (tensorGauge hr hs) C) := by
  obtain ⟨T, hT, ht, hc, hmeas⟩ := extend_integrand (fun g ↦ tensorPair (A g) (B g))
    hp hq hr hs hn (ha.mul hb) hm
  have h (x y) := hi (tensorGauge hp hq x * tensorGauge hr hs y)
    (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) _ (hmeas x y)
    (fun g ↦ (ht g x y).trans_eq (mul_assoc _ _ _))
  exact ⟨⟨T, fun g x y u v ↦ hT g (Projective.elementary x y) (Projective.elementary u v),
    hc, fun x y ↦ (h x y).1, fun x y ↦ (h x y).2.trans_eq (by ring),
    continuous_tensorGauge hp hq, continuous_tensorGauge hr hs⟩⟩

theorem matrix_integral_of_integrable {A : G → Pairing E U} {B : G → Pairing F V}
    {a b : G → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hs : Continuous s)
    (ha : CoeffBound A p r a) (hb : CoeffBound B q s b)
    (hn : ∀ g, 0 ≤ a g * b g)
    (hm : ∀ x y u v, AEStronglyMeasurable (fun g ↦ A g x u * B g y v) dg)
    (hi : Integrable (fun g ↦ a g * b g) dg) :
    Nonempty (MatrixIntegral dg A B (tensorGauge hp hq) (tensorGauge hr hs)
      (∫ g, a g * b g ∂dg)) := by
  apply matrix_integral hp hq hr hs ha hb hn hm
  intro k _ f hf h
  have hfi := (hi.mul_const k).mono' hf (Filter.Eventually.of_forall h)
  refine ⟨hfi, (integral_mono hfi.norm (hi.mul_const k) h).trans_eq ?_⟩
  rw [integral_mul_const, mul_comm]

end BMSZ.Analysis
