import CombUnipotent.Theory.WavefrontFourierPartial

/-! # Normalized transverse inversion at zero -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [μ.IsAddHaarMeasure]

variable (ν : Measure E) [ν.IsAddHaarMeasure] (U : E ≃L[ℝ] E)

def transverseMeasure : Measure (E × P) :=
  (frequencyMass ν U)⁻¹ • (volume.prod μ)

instance : (transverseMeasure μ ν U).IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.nnreal_smul _ (inv_ne_zero (frequency_nonzero ν U))

theorem transverse_inversion (φ : 𝓢(E × P,ℂ)) {g : P → ℝ} (hg : Continuous g)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hU : ∀ z y, 2 * Real.pi * ⟪z,U y⟫ = B z y) :
    (∫ y, (∫ p, φ p * phase (g p.2 + B p.1 y) ∂transverseMeasure μ ν U) ∂ν) =
      ∫ p, φ (0,p) * phase (g p) ∂μ := by
  obtain ⟨G,hG⟩ := partial_schwartz μ φ hg
  rw [← hG,← frequency_integral ν U G]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  simp only [transverseMeasure,integral_smul_nnreal_measure,← hU,
    partial_transform μ φ hg G hG]
  rw [NNReal.smul_def,Complex.real_smul,NNReal.coe_inv,Complex.ofReal_inv]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
