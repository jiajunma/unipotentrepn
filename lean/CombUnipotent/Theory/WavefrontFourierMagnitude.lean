import CombUnipotent.Theory.WavefrontFourierPhase

/-! # The scalar for the transformed additive Haar measure -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

open scoped NNReal

variable (ν : Measure E) [ν.IsAddHaarMeasure] (U : E ≃L[ℝ] E)

def frequencyMass : ℝ≥0 :=
  (ν.map U).addHaarScalarFactor volume

theorem frequency_map : ν.map U = frequencyMass ν U • volume := by
  let := U.isAddHaarMeasure_map ν
  exact Measure.isAddLeftInvariant_eq_smul_of_innerRegular (ν.map U) volume

theorem frequency_nonzero : frequencyMass ν U ≠ 0 := by
  let := U.isAddHaarMeasure_map ν
  intro h
  have hm := frequency_map ν U
  rw [h,zero_smul] at hm
  exact NeZero.ne _ hm

theorem frequency_integral (φ : 𝓢(E,ℂ)) :
    (∫ y, (((frequencyMass ν U : ℝ) : ℂ)⁻¹) * 𝓕⁻ φ (U y) ∂ν) = φ 0 := by
  let c := frequencyMass ν U
  have hc : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast frequency_nonzero ν U
  let Φ : 𝓢(E,ℂ) := 𝓕⁻ φ
  have he : (∫ t, 𝓕⁻ φ t) = φ 0 := by
    have h : 𝓕 (Φ : E → ℂ) 0 = φ 0 := by
      rw [← SchwartzMap.fourier_coe,show Φ = 𝓕⁻ φ from rfl,FourierTransform.fourier_fourierInv_eq]
    simpa only [Real.fourier_eq',inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,
      Complex.exp_zero,one_smul] using h
  rw [integral_const_mul]
  have h := integral_map_equiv (μ := ν) U.toHomeomorph.toMeasurableEquiv (Φ : E → ℂ)
  change (∫ t, 𝓕⁻ φ t ∂ν.map U) = (∫ y, 𝓕⁻ φ (U y) ∂ν) at h
  rw [← h,frequency_map ν U,integral_smul_nnreal_measure,he]
  change ((c : ℝ) : ℂ)⁻¹ * (((c : ℝ) : ℂ) * φ 0) = _
  rw [inv_mul_cancel_left₀ hc]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
