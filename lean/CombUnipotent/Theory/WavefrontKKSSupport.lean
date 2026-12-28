import CombUnipotent.Theory.WavefrontKKSLocal

/-! # Every open part of a regular orbit chart has positive measure -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {z : RealClasses C zs} (p : KKSChart z)

theorem KKSChart.positive_at {x : Chart V} (hx : x ∈ p.target) (ho : x ∈ stratum z)
    {U : Set (Chart V)} (hu : U ∈ 𝓝 x) : 0 < p.measure U := by
  obtain ⟨T,ht,hT,hx'⟩ := mem_nhds_iff.mp hu
  apply lt_of_lt_of_le _ (measure_mono ht)
  obtain ⟨ha,e⟩ := p.valid hx ho
  rw [← setLIntegral_one T,KKSChart.measure,
    param_restrict _ p.measurable p.measurable_weight _ hT.measurableSet measurable_const]
  simp only [one_mul]
  let w (y : ModelSpace p.dim) := ENNReal.ofReal (p.weight y)
  have hw : Measurable w := p.measurable_weight.ennreal_ofReal
  rw [lintegral_pos_iff_support hw,Measure.restrict_apply (measurableSet_support hw)]
  have h : p.domain ∩ p.coord ⁻¹' T ∈ 𝓝 (p.read x) :=
    inter_mem (p.open_domain.mem_nhds ha)
      ((p.density _ ha).1.continuousAt.preimage_mem_nhds (hT.mem_nhds (e.symm ▸ hx')))
  obtain ⟨D,hd,hD,hy⟩ := mem_nhds_iff.mp h
  have hs : D ⊆ Function.support w ∩ (p.domain ∩ p.coord ⁻¹' T) := by
    intro y hy'
    exact ⟨(ENNReal.ofReal_pos.mpr (p.positive y (hd hy').1)).ne',hd hy'⟩
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr
    (Measure.IsOpenPosMeasure.open_pos D hD ⟨_,hy⟩)) (measure_mono hs)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
