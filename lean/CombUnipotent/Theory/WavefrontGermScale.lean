import CombUnipotent.Theory.WavefrontGermReverse

/-! # Uniqueness fixes the Haar scalar of the parabolic coordinates -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] {P : Subgroup G} {i : K →* G}
    (hp : IsClosed (P : Set G)) (hi : Continuous i)
    (h : ∀ g : G, ∃ p : P, ∃ k : K, g = p.val * i k)
    (dp : Measure P) [dp.IsHaarMeasure]
    (dk : Measure K) [dk.IsMulLeftInvariant] [dk.IsMulRightInvariant]
    [dk.IsOpenPosMeasure] [IsFiniteMeasure dk]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

include hp hi h in
theorem product_haar_scale [dg.IsInvInvariant] :
    ∃ c : ℝ≥0, 0 < c ∧ (dp.prod dk).map (Iwasawa.factor P i) = c • dg := by
  let T (z : P × K) := (Iwasawa.factor P i z)⁻¹
  have mt : Measurable T := ((proper_factor hp hi).continuous.inv).measurable
  let m := (dp.prod dk).map T
  have : m.IsHaarMeasure := reverse_haar hp hi h dp dk dg
  refine ⟨m.haarScalarFactor dg,Measure.haarScalarFactor_pos_of_isHaarMeasure m dg,?_⟩
  have e := congrArg (Measure.map (fun x : G ↦ x⁻¹)) (Measure.isMulLeftInvariant_eq_smul m dg)
  rw [Measure.map_smul _ measurable_inv.aemeasurable,show dg.map (fun x ↦ x⁻¹) = dg from
    Measure.inv_eq_self dg] at e
  change ((dp.prod dk).map T).map (fun x ↦ x⁻¹) = _ at e
  rw [Measure.map_map measurable_inv mt] at e
  simpa only [Function.comp_def,T,inv_inv] using e

end BMSZ.Theory.WavefrontRow.Incidence.Germs
