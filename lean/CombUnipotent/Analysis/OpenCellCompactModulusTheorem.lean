import CombUnipotent.Analysis.OpenCellCompactModulusCompare

/-! # A conull orbit computes the stabilizer modulus -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal Pointwise
namespace Modulus
variable {S H K : Type*} [Group S] [Group H] [MeasurableSpace S] [MeasurableSpace H]
  [MeasurableSpace K] [TopologicalSpace S] [TopologicalSpace H]
  [BorelSpace S] [BorelSpace H] [T2Space H] [IsTopologicalGroup S] [IsTopologicalGroup H]
  {η : S →* H} {d : H → ℝ≥0∞} {r : K → H} {f : H → ℝ≥0∞}
  {dk : Measure K} {ds : Measure S}
variable [LocallyCompactSpace S] [SecondCountableTopology S] [SecondCountableTopology H]
  [WeaklyLocallyCompactSpace H]
  {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {q : H → Ω} {σ : Ω → H} {u : K → Ω}

theorem factor (ds : Measure S) [ds.IsHaarMeasure] (a : S) :
    ∃ c : ℝ≥0∞, ∀ F : S → ℝ≥0∞, Measurable F →
      (∫⁻ s, F (s*a) ∂ds) = c * ∫⁻ s, F s ∂ds := by
  let m := ds.map (fun s ↦ s*a)
  refine ⟨m.haarScalarFactor ds,fun F hF ↦ ?_⟩
  change (∫⁻ s, F ((fun s ↦ s*a) s) ∂ds) = _
  have e := lintegral_map (μ := ds) hF (measurable_mul_const a)
  rw [Measure.isMulLeftInvariant_eq_smul (ds.map (fun t ↦ t*a)) ds,
    lintegral_smul_measure,ENNReal.smul_def,smul_eq_mul] at e
  exact e.symm

theorem Chart.modulus (C : Chart dk u q η d)
    [IsFiniteMeasure dk] [NeZero dk] (hu : Measurable u) (hq : Continuous q)
    (hη : IsProperMap η) (hd : Measurable d)
    (ds : Measure S) [ds.IsHaarMeasure] (dh : Measure H) [dh.IsHaarMeasure]
    [dh.IsMulRightInvariant] (a : S) (F : S → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ s, F (s*a) ∂ds) = d (η a) * ∫⁻ s, F s ∂ds := by
  obtain ⟨σ,hσ,he⟩ := choose hq
  obtain ⟨f,hf,hn,ht⟩ := test dk ds hη (hσ.comp hu) hd C.positive C.finite
  obtain ⟨D,hD,h1⟩ := exists_compact_mem_nhds (1 : H)
  have hd₀ := ((isOpen_interior.measure_pos dh
    ⟨1,mem_interior_iff_mem_nhds.mpr h1⟩).trans_le (measure_mono interior_subset)).ne'
  have hx := weighted_left C ds hη.continuous.measurable hd hu hσ he dh
    ⟨D,hD.measurableSet,hd₀,hD.measure_lt_top.ne⟩ (η a⁻¹) hf
  obtain ⟨c,hc⟩ := factor ds a
  rw [compare_character C ds hη.continuous.measurable hd hu hσ hc hf] at hx
  have hh : d (η a⁻¹) * c = 1 :=
    (ENNReal.mul_left_inj hn ht).mp (hx.trans (one_mul _).symm)
  have h₁ : d 1 = 1 := by
    apply (ENNReal.mul_left_inj (C.positive 1) (C.finite 1)).mp
    simpa only [map_one,one_mul] using (C.covariant 1 1).symm
  have e : d (η a⁻¹) * d (η a) = 1 := by
    rw [← C.covariant,← map_mul,inv_mul_cancel,map_one,h₁]
  rw [hc F hF,(ENNReal.mul_right_inj (C.positive _) (C.finite _)).mp (hh.trans e.symm)]

end Modulus
end Compact
end BMSZ.Analysis.OpenCell
