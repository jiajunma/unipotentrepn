import CombUnipotent.Theory.WavefrontFourierInversion

/-! # The arbitrary Haar normalization of Fourier inversion -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

theorem haar_inversion (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ y, (∀ x, B x y = 0) → y = 0) (f : 𝓢(E,ℂ)) :
    ∃ φ : 𝓢(E,ℂ), ∀ y,
      (∫ x, φ x * Complex.exp ((B x y : ℂ) * Complex.I) ∂μ) = f y := by
  obtain ⟨φ,hφ⟩ := phase_inversion B hB f
  let c := μ.addHaarScalarFactor volume
  have hm : μ = c • volume := Measure.isAddLeftInvariant_eq_smul_of_innerRegular μ volume
  have hc : c ≠ 0 := by
    intro hc
    rw [hc,zero_smul] at hm
    exact NeZero.ne μ hm
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  refine ⟨((c : ℝ) : ℂ)⁻¹ • φ,fun y ↦ ?_⟩
  rw [hm,integral_smul_nnreal_measure]
  simp only [smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,hφ]
  change ((c : ℝ) : ℂ) * (((c : ℝ) : ℂ)⁻¹ * f y) = _
  rw [mul_inv_cancel_left₀ hc']

end BMSZ.Theory.WavefrontRow.Incidence.Germs
