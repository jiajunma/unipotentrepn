import CombUnipotent.Theory.WavefrontFourierFrequency

/-! # Schwartz inversion in arbitrary real bilinear coordinates -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

theorem phase_inversion (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hB : ∀ y, (∀ x, B x y = 0) → y = 0) (f : 𝓢(E,ℂ)) :
    ∃ φ : 𝓢(E,ℂ), ∀ y,
      (∫ x, φ x * Complex.exp ((B x y : ℂ) * Complex.I)) = f y := by
  obtain ⟨u,hu⟩ := frequency B hB
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ u.symm f
  let φ := 𝓕 g
  refine ⟨φ,fun y ↦ ?_⟩
  have h : 𝓕⁻ φ = g := FourierTransform.fourierInv_fourier_eq g
  have he : 𝓕⁻ (φ : E → ℂ) (u y) = f y := by
    rw [← SchwartzMap.fourierInv_coe,h]
    change f (u.symm (u y)) = _
    rw [u.symm_apply_apply]
  rw [Real.fourierInv_eq'] at he
  rw [← he]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  simp only [hu,smul_eq_mul]
  exact mul_comm _ _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
