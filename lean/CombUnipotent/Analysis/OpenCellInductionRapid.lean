import CombUnipotent.Analysis.OpenCellInductionSection

/-!
# Moderate growth and rapid decay of the scalar section

For each target seminorm the translated elementary section is estimated
by a vector seminorm, a growth power and a scalar section seminorm.
Rapid decay absorbs this growth and one integrable volume power.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory
open scoped NNReal

variable {E F W G : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [Group G] [MeasurableSpace G] {μ : Measure G}
  {δ : G →* (W →L[ℂ] W)} {M : E →ₗ[ℂ] F →ₗ[ℂ] W}

/-- The rapid bound may use a different scalar seminorm at every degree.
The same inverse power of the height is integrable throughout. -/
structure Rapid (μ : Measure G) (δ : G →* (W →L[ℂ] W)) (M : E →ₗ[ℂ] F →ₗ[ℂ] W) where
  height : G → ℝ
  pos : ∀ g, 0 < height g
  k : ℕ
  volume : Integrable (fun g ↦ (height g ^ k)⁻¹) μ
  estimate : ∀ r : Seminorm ℂ W, Continuous r →
    ∃ (m : ℕ) (p : Seminorm ℂ E) (b : G → F → ℝ), Continuous p ∧
      (∀ g x y, r (δ g (M x y)) ≤ p x * height g ^ m * b g y) ∧
      ∀ n : ℕ, ∃ q : Seminorm ℂ F, Continuous q ∧ ∀ g y, b g y ≤ q y * (height g ^ n)⁻¹

namespace Rapid
variable (R : Rapid μ δ M)

theorem bound {r : Seminorm ℂ W} (hr : Continuous r) :
    ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ F), Continuous p ∧ Continuous q ∧
      ∀ g x y, r (δ g (M x y)) ≤ (R.height g ^ R.k)⁻¹ * (p x * q y) := by
  obtain ⟨m,p,b,hp,h₁,h₂⟩ := R.estimate r hr
  obtain ⟨q,hq,h⟩ := h₂ (m + R.k)
  refine ⟨p,q,hp,hq,fun g x y ↦ ?_⟩
  have hg := R.pos g
  refine (h₁ g x y).trans ((mul_le_mul_of_nonneg_left (h g y)
    (mul_nonneg (apply_nonneg _ _) (pow_nonneg hg.le _))).trans_eq ?_)
  rw [pow_add,mul_inv]
  have e := mul_inv_cancel₀ (pow_ne_zero m hg.ne')
  calc
    _ = (R.height g ^ R.k)⁻¹ * (p x * q y) * (R.height g ^ m * (R.height g ^ m)⁻¹) := by ring
    _ = _ := by rw [e,mul_one]

variable [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W] [UniformContinuousConstSMul ℂ W]

include R in
/-- Even continuity of the initial tensor map follows from the bound
at the identity. -/
theorem extension :
    ∃ ι : CompletedTensor E F →L[ℂ] W, ∀ x y, ι (pureTensor x y) = M x y := by
  let D : Projective E F →ₗ[ℂ] W := TensorProduct.lift M
  have hD : Continuous D := by
    apply (PolynormableSpace.withSeminorms ℂ W).continuous_of_continuous_comp
    rintro ⟨s,hs⟩
    obtain ⟨p,q,hp,hq,h⟩ := R.bound hs
    let c : ℝ≥0 := ⟨(R.height 1 ^ R.k)⁻¹,inv_nonneg.mpr (pow_nonneg (R.pos _).le _)⟩
    apply Seminorm.continuous_of_le (q := c • Projective.gauge p q)
      (continuous_const.mul (Projective.continuous_projective hp hq))
    intro u
    apply (tensorGenerators p q).bound (s.comp D) c.val_nonneg _ u
    rintro ⟨x,y⟩
    have he := h 1 x y
    rw [map_one] at he
    exact he
  let D' : Projective E F →L[ℂ] W := ⟨D,hD⟩
  exact ⟨D'.fromCompletion,fun x y ↦ D'.fromCompletion_apply_coe (Projective.elementary x y)⟩

variable [TopologicalSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G]
  [TopologicalSpace.PseudoMetrizableSpace W]

include R in
/-- The same integrable inverse power works on the entire completion. -/
theorem controlled (hδ : ∀ w, Continuous (fun g ↦ δ g w)) :
    ∃ ι : CompletedTensor E F →L[ℂ] W, (∀ x y, ι (pureTensor x y) = M x y) ∧
      Control μ (fun g ↦ (δ g).comp ι) := by
  obtain ⟨ι,he⟩ := R.extension
  refine ⟨ι,he,control_of_pure (fun z ↦ (hδ (ι z)).stronglyMeasurable) ?_⟩
  intro r hr
  obtain ⟨p,q,hp,hq,h⟩ := R.bound hr
  refine ⟨_,p,q,R.volume,hp,hq,fun g ↦ inv_nonneg.mpr (pow_nonneg (R.pos g).le _),?_⟩
  intro g x y
  rw [ContinuousLinearMap.comp_apply,he]
  exact h g x y

end Rapid
end BMSZ.Analysis.OpenCell.Induction
