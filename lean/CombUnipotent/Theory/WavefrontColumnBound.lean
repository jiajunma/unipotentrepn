import CombUnipotent.Theory.WavefrontColumnSupport

/-! # A local compact majorant for the translated integral -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {f g : G → ℂ} {d : ℝ → G}

variable {P : Type} [TopologicalSpace P] [T2Space P]
    [MeasurableSpace P] [OpensMeasurableSpace P] (dp : Measure P)
    [IsFiniteMeasureOnCompacts dp]
    {a : P → G} (ha : IsProperMap a) {b : P → ℂ} (hb : Continuous b)
    (hf : Continuous f) (hs : HasCompactSupport f)

include ha hb hf hs

theorem compact_majorant {S : Set G} (hS : IsCompact S) :
    ∃ B : P → ℝ, Integrable B dp ∧
      ∀ x ∈ S, ∀ z, ‖f (a z*x) * b z‖ ≤ B z := by
  let T := a ⁻¹' ((fun w : G × G ↦ w.1*w.2⁻¹) '' (tsupport f ×ˢ S))
  have hT : IsCompact T := ha.isCompact_preimage
    ((hs.isCompact.prod hS).image (continuous_fst.mul continuous_snd.inv))
  have hc : Continuous (fun v : P × G ↦ f (a v.1*v.2) * b v.1) :=
    (hf.comp ((ha.continuous.comp continuous_fst).mul continuous_snd)).mul
      (hb.comp continuous_fst)
  obtain ⟨M,hM⟩ := (hT.prod hS).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨T.indicator (fun _ ↦ M),?_,?_⟩
  · rw [integrable_indicator_iff hT.measurableSet]
    exact integrableOn_const hT.measure_lt_top.ne
  intro x hx z
  by_cases hz : z ∈ T
  · rw [Set.indicator_of_mem hz]
    exact hM (z,x) ⟨hz,hx⟩
  have he : f (a z*x) = 0 := by
    by_contra hne
    exact hz ⟨(a z*x,x),⟨subset_tsupport f hne,hx⟩,mul_inv_cancel_right _ _⟩
  rw [Set.indicator_of_notMem hz,he,zero_mul,norm_zero]

theorem integrable (x : G) : Integrable (fun z ↦ f (a z*x) * b z) dp :=
  ((hf.comp (ha.continuous.mul continuous_const)).mul hb).integrable_of_hasCompactSupport
    (support_right ha hs b x)

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
