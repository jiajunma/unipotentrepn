import CombUnipotent.Theory.WavefrontVerticalRadical

/-! # The positive real dilation of a product with the nilradical -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {K E : Type} [MeasurableSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (dk : Measure K) (dR : Measure E) [dR.IsAddHaarMeasure]

theorem product_scale {t : ℝ} (ht : 0 < t) (f : K × E → ℂ) :
    (∫ z, f (z.1,t⁻¹ • z.2) ∂dk.prod dR) =
      (t : ℂ)^(finrank ℝ E) * ∫ z, f z ∂dk.prod dR := by
  let e : E ≃ᵐ E :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero ht.ne')).unit).toMeasurableEquiv
  have he : dR.map e = ENNReal.ofReal (t^(finrank ℝ E)) • dR := by
    change dR.map (fun x ↦ t⁻¹ • x) = _
    rw [Measure.map_addHaar_smul dR (inv_ne_zero ht.ne'),inv_pow,inv_inv,
      abs_of_nonneg (pow_nonneg ht.le _)]
  let E' := (MeasurableEquiv.refl K).prodCongr e
  have hm : (dk.prod dR).map E' = ENNReal.ofReal (t^(finrank ℝ E)) • dk.prod dR := by
    change (dk.prod dR).map (Prod.map id e) = _
    rw [← Measure.map_prod_map dk dR measurable_id e.measurable,
      Measure.map_id,he,Measure.prod_smul_right]
  have h := integral_map_equiv (μ := dk.prod dR) E' f
  rw [hm,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul,Complex.ofReal_pow] at h
  exact h.symm

end BMSZ.Theory.WavefrontRow.Incidence.Germs
