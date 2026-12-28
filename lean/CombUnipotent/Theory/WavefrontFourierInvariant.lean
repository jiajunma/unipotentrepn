import CombUnipotent.Theory.WavefrontFourierBare

/-! # Haar invariance under a compact group of real linear maps -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

open scoped ENNReal NNReal

variable {E K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Group K] [TopologicalSpace K] [CompactSpace K]

omit [MeasurableSpace E] [BorelSpace E] in
theorem invariant_domain (A : K → E ≃L[ℝ] E)
    (he : ∀ x, A 1 x = x) (hm : ∀ k l x, A (k*l) x = A k (A l x))
    (hc : Continuous (fun p : K × E ↦ A p.1 p.2)) :
    ∃ D : Set E, IsCompact D ∧ Metric.ball 0 1 ⊆ D ∧ ∀ k, (A k) ⁻¹' D = D := by
  let f := fun p : K × E ↦ A p.1 p.2
  let S := (Set.univ : Set K) ×ˢ Metric.closedBall (0 : E) 1
  refine ⟨f '' S,(isCompact_univ.prod (isCompact_closedBall 0 1)).image hc,
    fun x hx ↦ ⟨(1,x),⟨trivial,Metric.ball_subset_closedBall hx⟩,he _⟩,fun k ↦ ?_⟩
  ext x
  constructor
  · rintro ⟨⟨l,y⟩,hl,hl'⟩
    change A l y = A k x at hl'
    refine ⟨(k⁻¹*l,y),⟨trivial,hl.2⟩,?_⟩
    change A (k⁻¹*l) y = x
    rw [hm,hl',← hm,inv_mul_cancel,he]
  rintro ⟨⟨l,y⟩,hl,rfl⟩
  exact ⟨(k*l,y),⟨trivial,hl.2⟩,hm _ _ _⟩

theorem compact_haar_map (A : K → E ≃L[ℝ] E)
    (he : ∀ x, A 1 x = x) (hm : ∀ k l x, A (k*l) x = A k (A l x))
    (hc : Continuous (fun p : K × E ↦ A p.1 p.2))
    (μ : Measure E) [μ.IsAddHaarMeasure] (k : K) : μ.map (A k) = μ := by
  obtain ⟨D,hD,hb,hk⟩ := invariant_domain A he hm hc
  have h₀ : μ D ≠ 0 :=
    ne_of_gt ((Metric.isOpen_ball.measure_pos μ ⟨0,Metric.mem_ball_self zero_lt_one⟩).trans_le (measure_mono hb))
  let := (A k).isAddHaarMeasure_map μ
  let c := (μ.map (A k)).addHaarScalarFactor μ
  have h : μ.map (A k) = c • μ := Measure.isAddLeftInvariant_eq_smul_of_innerRegular _ _
  suffices c = 1 by rwa [this,one_smul] at h
  have hw : (c : ℝ≥0∞) * μ D = 1 * μ D := by
    rw [one_mul,← smul_eq_mul,← ENNReal.smul_def,← smul_apply,← h,
      Measure.map_apply (A k).continuous.measurable hD.measurableSet,hk]
  rwa [ENNReal.mul_left_inj h₀ hD.measure_lt_top.ne,ENNReal.coe_eq_one] at hw

end BMSZ.Theory.WavefrontRow.Incidence.Germs
