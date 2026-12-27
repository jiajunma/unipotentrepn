import CombUnipotent.Analysis.FormIntegral

/-!
# Coefficient integrals on the completed projective tensor product
-/

noncomputable section
namespace BMSZ.Analysis
open UniformSpace MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {G : Type*} [MeasurableSpace G] {dg : Measure G} {M : G → ℝ}

/-- It suffices to check the scalar products in the displayed paper formula. -/
theorem tensor_measurable (B : G → Pairing (Projective E F) (Projective U V))
    (h : ∀ x y u v, AEStronglyMeasurable
      (fun g ↦ B g (Projective.elementary x y) (Projective.elementary u v)) dg)
    (z w) : AEStronglyMeasurable (fun g ↦ B g z w) dg := by
  induction z using Projective.induct with
  | h x y =>
    induction w using Projective.induct with
    | h u v => exact h _ _ _ _
    | ha a b ha hb =>
      simp only [map_add]
      exact ha.add hb
  | ha a b ha hb =>
    simp only [map_add, LinearMap.add_apply]
    exact ha.add hb

variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]

/-- Uniqueness of the continuous extension, even for nonseparated factors. -/
theorem tensor_ext (A B : Pairing (CompletedTensor E F) (CompletedTensor U V))
    (ha : Continuous fun z : CompletedTensor E F × CompletedTensor U V ↦ A z.1 z.2)
    (hb : Continuous fun z : CompletedTensor E F × CompletedTensor U V ↦ B z.1 z.2)
    (h : ∀ x y u v, A (pureTensor x y) (pureTensor u v) = B (pureTensor x y) (pureTensor u v)) :
    A = B := by
  have he : (fun z : CompletedTensor E F × CompletedTensor U V ↦ A z.1 z.2) =
      fun z ↦ B z.1 z.2 := by
    refine Completion.denseRange_coe₂.equalizer ha hb ?_
    funext z
    obtain ⟨a, b⟩ := z
    change A a b = B a b
    induction a using Projective.induct with
    | h x y =>
      induction b using Projective.induct with
      | h u v => exact h _ _ _ _
      | ha a b ha hb => rw [Completion.coe_add, map_add, map_add, ha, hb]
    | ha x y hx hy =>
      rw [Completion.coe_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  exact LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ congrFun he (x, y)

variable {p : Seminorm ℂ E} {q : Seminorm ℂ F} {r : Seminorm ℂ U} {s : Seminorm ℂ V}

/-- Extend the integrand itself. Measurability only needs to be supplied on simple tensors. -/
theorem extend_integrand (B : G → Pairing (Projective E F) (Projective U V))
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hs : Continuous s)
    (hM : ∀ g, 0 ≤ M g)
    (h : ∀ g x y u v, ‖B g (Projective.elementary x y) (Projective.elementary u v)‖ ≤
      M g * (p x * q y) * (r u * s v))
    (hm : ∀ x y u v, AEStronglyMeasurable
      (fun g ↦ B g (Projective.elementary x y) (Projective.elementary u v)) dg) :
    ∃ T : G → Pairing (CompletedTensor E F) (CompletedTensor U V),
      (∀ g (z : Projective E F) (w : Projective U V), T g z w = B g z w) ∧
      (∀ g z w, ‖T g z w‖ ≤ M g * tensorGauge hp hq z * tensorGauge hr hs w) ∧
      (∀ g, Continuous fun a : CompletedTensor E F × CompletedTensor U V ↦ T g a.1 a.2) ∧
      ∀ z w, AEStronglyMeasurable (fun g ↦ T g z w) dg := by
  choose T he ht hc using fun g ↦ extend_tensor_pair (B g) hp hq hr hs (hM g) (h g)
  refine ⟨T, he, ht, hc, pairing_measurable Completion.denseRange_coe Completion.denseRange_coe
    (continuous_tensorGauge hp hq) (continuous_tensorGauge hr hs) T hM ht ?_⟩
  intro a b
  simp only [he]
  exact tensor_measurable B hm _ _

/-- In (6.8) and its analogue following (7.3), even the extended pairing
is the integral of the extended coefficients, with an absolute bound. -/
theorem tensor_integral (B : G → Pairing (Projective E F) (Projective U V))
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hs : Continuous s)
    (hM : ∀ g, 0 ≤ M g) (hi : Integrable M dg)
    (h : ∀ g x y u v, ‖B g (Projective.elementary x y) (Projective.elementary u v)‖ ≤
      M g * (p x * q y) * (r u * s v))
    (hm : ∀ x y u v, AEStronglyMeasurable
      (fun g ↦ B g (Projective.elementary x y) (Projective.elementary u v)) dg) :
    ∃ (T : G → Pairing (CompletedTensor E F) (CompletedTensor U V))
      (A : Pairing (CompletedTensor E F) (CompletedTensor U V)),
      (∀ g (z : Projective E F) (w : Projective U V), T g z w = B g z w) ∧
      (Continuous fun a : CompletedTensor E F × CompletedTensor U V ↦ A a.1 a.2) ∧
      ∀ z w, Integrable (fun g ↦ T g z w) dg ∧
        (∫ g, ‖T g z w‖ ∂dg) ≤ (∫ g, M g ∂dg) * tensorGauge hp hq z * tensorGauge hr hs w ∧
        A z w = ∫ g, T g z w ∂dg := by
  obtain ⟨T, he, ht, -, hm'⟩ := extend_integrand B hp hq hr hs hM h hm
  obtain ⟨A, hc, ha⟩ := integrate_dominated T (continuous_tensorGauge hp hq)
    (continuous_tensorGauge hr hs) hi ht hm'
  exact ⟨T, A, he, hc, ha⟩

end BMSZ.Analysis
