import CombUnipotent.Theory.ParabolicTraceLeft

/-! # Fix the Levi Haar scalar from the ambient Haar measure -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical NNReal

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

theorem scale (μ : Measure M) [μ.IsHaarMeasure] :
    ∃ a : NNReal, 0 < a ∧ d.staged μ = a • d.dg := by
  let _ := d.compact
  let : SecondCountableTopology p.K := inferInstanceAs (SecondCountableTopology (p.K : Set G))
  have hr : d.dg.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self d.dg]
    infer_instance
  have := d.parabolic_haar μ
  have h (g : G) : ∃ a : d.P, ∃ t : p.K, g = a.val * p.K.subtype t := by
    obtain ⟨a,t,rfl⟩ := d.cover g
    exact ⟨a,t,rfl⟩
  exact product_haar_scale d.closed continuous_subtypeVal h
    ((μ.prod d.dn).map d.pair) d.dk d.dg

theorem normalized [T2Space M] :
    ∃ μ : Measure M, μ.IsHaarMeasure ∧ d.staged μ = d.dg := by
  let _ := d.compact
  let : SecondCountableTopology p.K := inferInstanceAs (SecondCountableTopology (p.K : Set G))
  let : LocallyCompactSpace p.N := d.radical.locallyCompactSpace
  let : SecondCountableTopology p.N := inferInstanceAs (SecondCountableTopology (p.N : Set G))
  let μ : Measure M := Measure.haar
  obtain ⟨a,ha,e⟩ := d.scale μ
  refine ⟨a⁻¹ • μ,Measure.IsHaarMeasure.nnreal_smul _ (inv_ne_zero ha.ne'),?_⟩
  have hm := d.continuous.measurable
  have ht := (proper_factor (P := d.P)
    (i := p.K.subtype) d.closed continuous_subtypeVal).continuous.measurable
  unfold staged at *
  rw [Measure.prod_smul_left,Measure.map_smul _ hm.aemeasurable,Measure.prod_smul_left,
    Measure.map_smul _ ht.aemeasurable,e,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
