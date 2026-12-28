import CombUnipotent.Theory.WavefrontFourierUniform

/-! # An integral with an isometric model for its derivative -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P]
    {μ : Measure P} {f : P → E → ℂ}

theorem derivative_under {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace A] [CompleteSpace B]
    [CompleteSpace E] (L : B ≃ₗᵢ[ℝ] (E →L[ℝ] A)) (F : E → P → A) (G : E → P → B)
    (hf : ∀ x, Integrable (F x) μ) (hg : ∀ x, Integrable (G x) μ)
    (hh : ∃ b : P → ℝ, Integrable b μ ∧ ∀ x p, ‖G x p‖ ≤ b p)
    (hd : ∀ p x, HasFDerivAt (fun y ↦ F y p) (L (G x p)) x) (x : E) :
    HasFDerivAt (fun y ↦ ∫ p, F y p ∂μ) (L (∫ p, G x p ∂μ)) x := by
  obtain ⟨b,hb,he⟩ := hh
  rw [← show (∫ p, L (G x p) ∂μ) = L (∫ p, G x p ∂μ) from
    L.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (hg x)]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := fun y p ↦ L (G y p)) (s := Set.univ) univ_mem
    (Eventually.of_forall fun y ↦ (hf y).aestronglyMeasurable) (hf x)
    (L.continuous.comp_aestronglyMeasurable (hg x).aestronglyMeasurable)
    (Eventually.of_forall fun p y _ ↦ ?_) hb (Eventually.of_forall fun p y _ ↦ hd p y)
  rw [L.norm_map]
  exact he _ _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
