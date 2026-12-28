import CombUnipotent.Theory.ParabolicTraceFactors

/-! # The product law gives left Haar measure on the parabolic -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [MeasurableSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

namespace Factors
variable (d : Factors p)
variable [IsTopologicalGroup M] [BorelSpace M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
variable (μ : Measure M) [μ.IsHaarMeasure]

theorem parabolic_haar : ((μ.prod d.dn).map d.pair).IsHaarMeasure := by
  let N := p.N
  let : LocallyCompactSpace N := d.radical.locallyCompactSpace
  let : SecondCountableTopology N :=
    inferInstanceAs (SecondCountableTopology (N : Set G))
  have hp : IsProperMap d.pair := d.homeo.isProperMap
  have hm := hp.continuous.measurable
  apply map_haar hp (d.unique.2)
  constructor
  intro g
  have onto : Function.Surjective d.pair := d.unique.2
  obtain ⟨⟨r,t⟩,rfl⟩ := onto g
  apply Measure.ext_of_lintegral
  intro f hf
  have hf' : Measurable (fun p ↦ f (d.pair (r,t) * p)) :=
    hf.comp (measurable_const_mul _)
  rw [lintegral_map hf (measurable_const_mul _),lintegral_map hf' hm,lintegral_map hf hm,
    lintegral_prod (fun z ↦ f (d.pair (r,t) * d.pair z)) (hf'.comp hm).aemeasurable,
    lintegral_prod (fun z ↦ f (d.pair z)) (hf.comp hm).aemeasurable]
  rw [← lintegral_mul_left_eq_self (fun l ↦ ∫⁻ n, f (d.pair (l,n)) ∂d.dn) r]
  apply lintegral_congr
  intro l
  have hs := d.normal l t
  let s : N := ⟨(p.embed l)⁻¹ * t.val * p.embed l,hs⟩
  rw [← lintegral_mul_left_eq_self (fun n ↦ f (d.pair (r*l,n))) s]
  apply lintegral_congr
  intro n
  apply congrArg f
  apply Subtype.ext
  change p.embed r * t.val * (p.embed l * n.val) = p.embed (r*l) * ((p.embed l)⁻¹ * t.val * p.embed l * n.val)
  rw [map_mul]
  group

end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
