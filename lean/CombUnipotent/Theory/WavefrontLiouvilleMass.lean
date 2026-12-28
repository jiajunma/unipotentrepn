import CombUnipotent.Theory.WavefrontFourierMagnitude

/-! # The Fourier mass as a ratio of ordinary densities -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] (U : E ≃L[ℝ] E)

def frequencyJacobian : ℝ≥0 :=
  ⟨|LinearMap.det U.toLinearEquiv.toLinearMap|,abs_nonneg _⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem frequencyJacobian_ne : frequencyJacobian U ≠ 0 := by
  exact NNReal.coe_ne_zero.mp (abs_ne_zero.mpr U.toLinearEquiv.isUnit_det'.ne_zero)

theorem frequency_volume :
    (volume : Measure E).map U.symm = frequencyJacobian U • volume := by
  ext s hs
  rw [Measure.map_apply U.symm.continuous.measurable hs,smul_apply,ENNReal.smul_def,smul_eq_mul]
  have he : U.symm ⁻¹' s = U.toLinearEquiv.toLinearMap '' s := by
    ext x
    exact ⟨fun h ↦ ⟨U.symm x,h,U.apply_symm_apply x⟩,
      fun ⟨y,hy,h⟩ ↦ by
        change U y = x at h
        rw [← h,Set.mem_preimage,U.symm_apply_apply]
        exact hy⟩
  rw [he,Measure.addHaar_image_linearMap]
  rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)]
  rfl

theorem frequency_scalar :
    ν.addHaarScalarFactor volume = frequencyMass ν U * frequencyJacobian U := by
  have he := congrArg (Measure.map U.symm) (frequency_map ν U)
  rw [Measure.map_map U.symm.continuous.measurable U.continuous.measurable,
    show U.symm ∘ U = fun x ↦ x from funext U.symm_apply_apply,Measure.map_id',
    Measure.map_smul _ U.symm.continuous.measurable.aemeasurable,frequency_volume,
    smul_smul] at he
  have h (μ : Measure E) [μ.IsAddHaarMeasure] (t : ℝ≥0) (h : μ = t • volume) :
      μ.addHaarScalarFactor volume = t := by
    subst μ
    rw [Measure.addHaarScalarFactor_smul,Measure.addHaarScalarFactor_self,smul_eq_mul,mul_one]
  exact h ν _ he

end BMSZ.Theory.WavefrontRow.Incidence.Germs
