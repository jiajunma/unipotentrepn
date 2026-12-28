import CombUnipotent.Theory.WavefrontKKSRegion

/-! # The weighted image measures agree on their common part -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] {z : RealClasses C zs}
    {S : Set E} {φ : E → Chart V} {w : E → ℝ} {q : Chart V → ℝ≥0∞}

theorem KKSChart.overlap [FiniteDimensional ℝ E] [DecidableEq ι] (p : KKSChart z)
    (b : Basis ι ℝ E) (hs : IsOpen S) (hφ : Measurable φ) (hi : Set.InjOn φ S)
    (ho : Set.MapsTo φ S (stratum z)) (hw : Measurable w)
    (hd : ∀ x ∈ S, ParamDensity C b φ x (w x)) :
    p.measure.restrict (φ '' S) = (paramMeasure b φ w S).restrict p.target := by
  have ht := p.open_target.measurableSet
  have hm := hs.measurableSet.image_of_measurable_injOn hφ hi
  apply Measure.ext_of_lintegral
  intro f hf
  rw [KKSChart.measure,param_restrict _ p.measurable p.measurable_weight _ hm hf,
    param_restrict _ hφ hw _ ht hf,← p.overlap_image ho]
  apply kks_compare C _ _ (hs.measurableSet.inter (hφ ht)) (p.overlap_inj hi ho)
  · exact fun x hx ↦ (p.smooth_read (φ x) hx.2).comp x (hd x hx.1).1
  · exact fun x hx ↦ p.overlap_local hs ho hx (hd x hx.1).1
  · exact fun x hx ↦ hd x hx.1
  · exact fun x hx ↦ p.density _ (p.valid hx.2 (ho hx.1)).1

end BMSZ.Theory.WavefrontRow.Incidence.Germs
