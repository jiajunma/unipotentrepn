import CombUnipotent.Theory.WavefrontLiouvilleMass
import CombUnipotent.Theory.WavefrontFourierNormalize

/-! # The compatible radical measure and independence of ambient normalization -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] (U : E ≃L[ℝ] E)

theorem frequency_cancel :
    (frequencyMass ν U)⁻¹ • ν = frequencyJacobian U • volume := by
  have h := Measure.isAddLeftInvariant_eq_smul_of_innerRegular ν volume
  rw [frequency_scalar ν U] at h
  exact (congrArg (fun μ : Measure E ↦ (frequencyMass ν U)⁻¹ • μ) h).trans
    (by rw [smul_smul,inv_mul_cancel_left₀ (frequency_nonzero ν U)])

/-- If the compact quotient has density c in the compact lift coordinates,
this is the corresponding radical Haar measure. -/
def pairedHaar (U : E ≃L[ℝ] E) (c : ℝ≥0) : Measure E :=
  (c⁻¹ * frequencyJacobian U) • volume

instance (c : ℝ≥0) [NeZero c] : (pairedHaar U c).IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.nnreal_smul _
    (mul_ne_zero (inv_ne_zero (NeZero.ne c)) (frequencyJacobian_ne U))

theorem pairedHaar_calibration (c : ℝ≥0) [NeZero c] :
    (frequencyMass (pairedHaar U c) U)⁻¹ = c := by
  have h := frequency_scalar (pairedHaar U c) U
  have he : (pairedHaar U c).addHaarScalarFactor volume = c⁻¹ * frequencyJacobian U := by
    unfold pairedHaar
    rw [Measure.addHaarScalarFactor_smul,Measure.addHaarScalarFactor_self,smul_eq_mul,mul_one]
  have hf := mul_right_cancel₀ (frequencyJacobian_ne U) (h.symm.trans he)
  rw [hf,inv_inv]

theorem transverse_product {F : Type} [MeasurableSpace F] (η : Measure F)
    [SFinite η] : transverseMeasure (η.prod ν) ν U =
      volume.prod (η.prod (frequencyJacobian U • volume)) := by
  rw [← frequency_cancel ν U,Measure.prod_smul_right,Measure.prod_smul_right]
  rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
