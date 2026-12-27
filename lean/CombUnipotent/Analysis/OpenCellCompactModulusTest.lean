import CombUnipotent.Analysis.OpenCellCompactModulusRight

/-! # A compact test with finite and positive integral -/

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

omit [TopologicalSpace H] [BorelSpace H] [T2Space H] [MeasurableSpace H] [IsTopologicalGroup H] in
theorem bound (ds : Measure S) [ds.IsMulLeftInvariant] (η : S →* H)
    (C : Set H) (x : H) :
    ds {s : S | η s⁻¹ * x ∈ C} ≤ ds (η ⁻¹' (C * C⁻¹)) := by
  by_cases h : ∃ s : S, η s⁻¹*x ∈ C
  · obtain ⟨s,hs⟩ := h
    have hsub : {t : S | η t⁻¹*x ∈ C} ⊆ (fun t ↦ s⁻¹ * t) ⁻¹' (η ⁻¹' (C * C⁻¹)) := by
      intro t ht
      exact ⟨_,hs,(η t⁻¹*x)⁻¹,by simpa using ht,by
        change η s⁻¹*x*(η t⁻¹*x)⁻¹ = η (s⁻¹*t)
        rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right,← map_inv,inv_inv,map_mul]⟩
    refine (measure_mono hsub).trans_eq ?_
    exact measure_preimage_mul ds s⁻¹ _
  rw [show {t : S | η t⁻¹ * x ∈ C} = ∅ from Set.eq_empty_iff_forall_notMem.mpr (fun t ht ↦ h ⟨t,ht⟩),
    measure_empty]
  exact bot_le

theorem test [SecondCountableTopology H] [SigmaCompactSpace H]
    (dk : Measure K) (ds : Measure S) [IsFiniteMeasure dk] [NeZero dk]
    [ds.IsMulLeftInvariant] [SFinite ds] [NeZero ds] [IsFiniteMeasureOnCompacts ds]
    (hη : IsProperMap η) (hr : Measurable r) (hd : Measurable d)
    (hn : ∀ y, d y ≠ 0) (ht : ∀ y, d y ≠ ⊤) :
    ∃ F, Measurable F ∧ weighted dk ds η r d F ≠ 0 ∧ weighted dk ds η r d F ≠ ⊤ := by
  obtain ⟨C,hC,e⟩ := (isSigmaCompact_univ : IsSigmaCompact (Set.univ : Set H))
  have hm := sample_meas hη.continuous.measurable hr
  have hc : ∃ n, (dk.prod ds) (sample η r ⁻¹' C n) ≠ 0 := by
    by_contra! he
    have h := measure_iUnion_null he
    rw [← Set.preimage_iUnion,e,Set.preimage_univ] at h
    rw [← Set.univ_prod_univ,Measure.prod_prod] at h
    exact (mul_ne_zero (NeZero.ne (dk Set.univ)) (NeZero.ne (ds Set.univ))) h
  obtain ⟨n,hpos⟩ := hc
  have hv := (hC n).measurableSet
  let F := (C n).indicator d
  refine ⟨F,hd.indicator hv,?_⟩
  have h : weighted dk ds η r d F = (dk.prod ds) (sample η r ⁻¹' C n) := by
    rw [product dk ds hη.continuous.measurable hr hd (hd.indicator hv),
      ← lintegral_indicator_one (hv.preimage hm)]
    apply lintegral_congr
    intro z
    by_cases hz : sample η r z ∈ C n
    · simp [hz,ENNReal.inv_mul_cancel (hn _) (ht _)]
    simp [hz]
  rw [h]
  refine ⟨hpos,?_⟩
  rw [Measure.prod_apply (hv.preimage hm)]
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_mono (fun k ↦ bound ds η (C n) (r k))) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (hη.isCompact_preimage ((hC n).mul (hC n).inv)).measure_lt_top
    (measure_lt_top dk _)

end Modulus
end Compact
end BMSZ.Analysis.OpenCell
