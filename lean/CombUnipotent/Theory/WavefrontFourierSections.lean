import CombUnipotent.Theory.WavefrontFourierModulate

/-! # Integrating one coordinate of a Schwartz function -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [μ.IsAddHaarMeasure]

theorem norm_weight_integrable :
    Integrable (fun p : P ↦ ((1 + ‖p‖)^(finrank ℝ P + 1))⁻¹) μ := by
  have h : (finrank ℝ P : ℝ) < ((finrank ℝ P + 1 : ℕ) : ℝ) := by simp
  refine (integrable_one_add_norm (μ := μ) h).congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.rpow_neg (show 0 ≤ 1 + ‖x‖ by positivity),Real.rpow_natCast]

theorem product_uniform (φ : 𝓢(E × P,ℂ)) :
    UniformFamily μ (fun p x ↦ φ (x,p)) := by
  let A := ContinuousLinearMap.inl ℝ E P
  let b := ContinuousLinearMap.inr ℝ E P
  have h : ∀ x p, A x + b p = (x,p) := fun x p ↦ Prod.ext (add_zero x) (zero_add p)
  have ha := affine_uniform φ (fun _ : P ↦ A) b continuous_const b.continuous
    (fun p ↦ 1 + ‖p‖) (fun p ↦ by positivity) (finrank ℝ P + 1) (norm_weight_integrable μ)
    zero_le_one zero_le_one (norm_nonneg A)
    (by
      intro x p
      rw [h,one_mul,Prod.norm_def]
      exact (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one))
    (by intro x p;rw [h,one_mul,Prod.norm_def];exact add_le_add le_rfl (le_max_right _ _))
    (fun _ ↦ le_rfl)
  change UniformFamily μ (fun p x ↦ φ (A x + b p)) at ha
  simpa only [h] using ha

end BMSZ.Theory.WavefrontRow.Incidence.Germs
