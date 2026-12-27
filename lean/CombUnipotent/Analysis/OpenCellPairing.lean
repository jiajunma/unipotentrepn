import CombUnipotent.Analysis.OpenCell

/-!
# The weak form of the open-cell pairing identity

A weak integral is specified by its values against individual vectors of
the opposite space. This formulation does not require a norm on the
original Fréchet spaces.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory MeasureTheory.Measure

variable {G X E F : Type*} [Group G]

/-- The scalar in the open-cell average at a point of the compact factor. -/
def scalar (χ : G →* ℂ) (f : G → X → ℂ) (x : X) (g : G) : ℂ :=
  χ g * f g⁻¹ x

variable (χ : G →* ℂ) (f f' : G → X → ℂ)
  (B : E → F → ℂ) (u : G → E) (v : G → F)

/-- The two independent averaging variables, before taking the weak integrals. -/
def paired (q : X × G × G) : ℂ :=
  scalar χ f q.1 q.2.1 * (scalar χ f' q.1 q.2.2 * B (u q.2.1) (v q.2.2))

/-- The group coefficient times the two open-cell sections in the original order. -/
def original (p : G × X × G) : ℂ :=
  B (u p.1) (v 1) * (χ p.1 * f (p.1⁻¹ * p.2.2) p.2.1 * f' p.2.2 p.2.1)

theorem original_eq (hχ : ∀ g, χ g * χ g = 1)
    (hi : ∀ h g, B (u (h * g)) (v h) = B (u g) (v 1)) :
    original χ f f' B u v = paired χ f f' B u v ∘ changeVars := by
  funext p
  rcases p with ⟨g,x,h⟩
  simp only [original,Function.comp_apply,changeVars,paired,scalar,mul_inv_rev,inv_inv,
    map_mul,hi]
  calc
    _ = B (u g) (v 1) * (χ g * f (g⁻¹ * h) x * f' h x) * (χ h⁻¹ * χ h⁻¹) := by
      rw [hχ,mul_one]
    _ = _ := by ring

/-- Weak pairing against an arbitrary fixed vector of the second space. -/
def WeakAverage [MeasurableSpace G] (μ : Measure G) (b : E → F → ℂ)
    (a : X → G → ℂ) (w : G → E) (z : X → E) : Prop :=
  ∀ x v, Integrable (fun g ↦ a x g * b (w g) v) μ ∧
    b (z x) v = ∫ g, a x g * b (w g) v ∂μ

variable [MeasurableSpace G] [MeasurableSpace X]
  {μ : Measure G} {ν : Measure X} {ξ : X → E} {ξ' : X → F}

/-- The open-cell expression supplied by quotient integration and equivariance. -/
def sectionPair (μ : Measure G) (ν : Measure X) (g : G) : ℂ :=
  ∫ x, ∫ h, χ g * f (g⁻¹ * h) x * f' h x ∂μ ∂ν

omit [MeasurableSpace X] in
theorem weak_evaluation
    (hl : WeakAverage μ B (scalar χ f) u ξ)
    (hr : WeakAverage μ (flip B) (scalar χ f') v ξ') (x : X) :
    B (ξ x) (ξ' x) = ∫ y, ∫ z, paired χ f f' B u v (x,y,z) ∂μ ∂μ := by
  rw [(hl x (ξ' x)).2]
  apply integral_congr_ae
  filter_upwards with y
  change scalar χ f x y * flip B (ξ' x) (u y) = _
  rw [(hr x (u y)).2]
  exact (integral_const_mul _ _).symm

section
variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [SFinite ν]
  [IsMulLeftInvariant μ] [IsInvInvariant μ]

/-- Absolute integrability before changing the order in the paper. -/
theorem original_integrable (hχ : ∀ g, χ g * χ g = 1)
    (hi : ∀ h g, B (u (h * g)) (v h) = B (u g) (v 1))
    (hk : Integrable (paired χ f f' B u v) (ν.prod (μ.prod μ))) :
    Integrable (original χ f f' B u v) (μ.prod (ν.prod μ)) := by
  rw [original_eq χ f f' B u v hχ hi]
  exact integrable_change hk

/-- The original coefficient is integrable and the target coefficient is integrable.
The section pairing is the only disintegration input in this statement. -/
theorem weak_pairing (hχ : ∀ g, χ g * χ g = 1)
    (hi : ∀ h g, B (u (h * g)) (v h) = B (u g) (v 1))
    (hk : Integrable (paired χ f f' B u v) (ν.prod (μ.prod μ)))
    (hl : WeakAverage μ B (scalar χ f) u ξ)
    (hr : WeakAverage μ (flip B) (scalar χ f') v ξ')
    {P : G → ℂ} (hp : ∀ᵐ g ∂μ, P g = sectionPair χ f f' μ ν g) :
    Integrable (fun g ↦ B (u g) (v 1) * P g) μ ∧
    Integrable (fun x ↦ B (ξ x) (ξ' x)) ν ∧
    (∫ g, B (u g) (v 1) * P g ∂μ) = ∫ x, B (ξ x) (ξ' x) ∂ν := by
  have ho := original_integrable χ f f' B u v hχ hi hk
  have h₁ : (fun g ↦ B (u g) (v 1) * P g) =ᵐ[μ]
      fun g ↦ ∫ x, ∫ h, original χ f f' B u v (g,x,h) ∂μ ∂ν := by
    filter_upwards [hp] with g hg
    simp only [hg,sectionPair,original,integral_const_mul]
  have h₂ : (fun x ↦ B (ξ x) (ξ' x)) =ᵐ[ν]
      fun x ↦ ∫ y, ∫ z, paired χ f f' B u v (x,y,z) ∂μ ∂μ :=
    Filter.Eventually.of_forall (weak_evaluation χ f f' B u v hl hr)
  refine ⟨(iterated_integrable ho).congr h₁.symm,(iterated_integrable hk).congr h₂.symm,?_⟩
  rw [integral_congr_ae h₁,integral_congr_ae h₂,← three ho,← three hk,
    original_eq χ f f' B u v hχ hi]
  exact integral_change hk

end

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [IsFiniteMeasure ν]
  [IsMulLeftInvariant μ] [IsInvInvariant μ]

/-- A version using only one-group bounds for the analytic part. -/
theorem weak_pairing_of_bound (hχ : ∀ g, χ g * χ g = 1)
    (hi : ∀ h g, B (u (h * g)) (v h) = B (u g) (v 1))
    (hm : AEStronglyMeasurable (paired χ f f' B u v) (ν.prod (μ.prod μ)))
    {a b : G → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (h : ∀ x g h, ‖paired χ f f' B u v (x,g,h)‖ ≤ a g * b h)
    (hl : WeakAverage μ B (scalar χ f) u ξ)
    (hr : WeakAverage μ (flip B) (scalar χ f') v ξ')
    {P : G → ℂ} (hp : ∀ᵐ g ∂μ, P g = sectionPair χ f f' μ ν g) :
    Integrable (original χ f f' B u v) (μ.prod (ν.prod μ)) ∧
    Integrable (fun g ↦ B (u g) (v 1) * P g) μ ∧
    Integrable (fun x ↦ B (ξ x) (ξ' x)) ν ∧
    (∫ g, B (u g) (v 1) * P g ∂μ) = ∫ x, B (ξ x) (ξ' x) ∂ν := by
  have hk := integrable_majorant hm ha hb h
  exact ⟨original_integrable χ f f' B u v hχ hi hk,weak_pairing χ f f' B u v hχ hi hk hl hr hp⟩

end BMSZ.Analysis.OpenCell
