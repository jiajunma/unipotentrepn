import CombUnipotent.Theory.ParabolicTraceHaar

/-! # Uniqueness of the Levi normalization relative to the three fixed measures -/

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
variable [IsTopologicalGroup M] [T2Space M] [BorelSpace M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G]

theorem unique_measure (μ : Measure M) [μ.IsHaarMeasure] (h : d.staged μ = d.dg) :
    μ = d.dm := by
  let _ := d.compact
  let : SecondCountableTopology p.K := inferInstanceAs (SecondCountableTopology (p.K : Set G))
  let : LocallyCompactSpace p.N := d.radical.locallyCompactSpace
  let : SecondCountableTopology p.N := inferInstanceAs (SecondCountableTopology (p.N : Set G))
  let c := μ.haarScalarFactor d.dm
  have e : μ = c • d.dm := Measure.isMulLeftInvariant_eq_smul μ d.dm
  have hm := d.continuous.measurable
  have ht := (proper_factor (P := d.P)
    (i := p.K.subtype) d.closed continuous_subtypeVal).continuous.measurable
  have a : c • d.dg = d.dg := by
    apply Eq.trans _ h
    rw [e,← d.dm_normalized,staged,staged,Measure.prod_smul_left,Measure.map_smul _ hm.aemeasurable,
      Measure.prod_smul_left,Measure.map_smul _ ht.aemeasurable]
  obtain ⟨⟨g,hg⟩,hs,hp,hn⟩ := exists_continuous_nonneg_pos (1 : G)
  let f : G → ℂ := fun x ↦ g x
  have h₀ : (∫ x, f x ∂d.dg) ≠ 0 := by
    unfold f
    rw [integral_complex_ofReal,Complex.ofReal_ne_zero]
    exact (hg.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs hp hn).ne'
  have hc : c = 1 := by
    have ha := congrArg (fun ν ↦ ∫ x, f x ∂ν) a
    apply NNReal.eq
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ h₀
    simpa only [integral_smul_nnreal_measure,NNReal.smul_def,NNReal.coe_one,Complex.ofReal_one,
      one_mul,Complex.real_smul] using ha
  rw [e,hc,one_smul]

end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
