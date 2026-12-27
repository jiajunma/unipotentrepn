import CombUnipotent.Analysis.CartanRegularModels

/-!
# Local uniqueness of the polar volume

Instead of specifying a global system of angular representatives one
may use any single nonempty regular patch.
-/

noncomputable section
namespace BMSZ.Analysis.Polar
open MeasureTheory Set RootDensity
open scoped ENNReal

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

section Local

variable (dg ν : Measure G) [SigmaFinite dg] [dg.IsMulRightInvariant] [SigmaFinite ν]

omit [MeasurableInv G] in
theorem translate_integral (S T : Set G) (ht : MeasurableSet T) :
    (∫⁻ g, ν (((fun y ↦ g * y) ⁻¹' T) ∩ S) ∂dg) = dg T * ν S := by
  let W := (fun a : G × G ↦ a.1 * a.2) ⁻¹' T
  have hw : MeasurableSet W := measurable_mul ht
  have h : ∀ g, ν (((fun y ↦ g * y) ⁻¹' T) ∩ S) =
      ν.restrict S (Prod.mk g ⁻¹' W) := by
    intro g
    rw [Measure.restrict_apply (hw.preimage (show Measurable (Prod.mk g : G → G × G) from measurable_const.prodMk measurable_id))]
    rfl
  simp_rw [h]
  rw [← Measure.prod_apply hw,Measure.prod_apply_symm hw]
  have he : ∀ y : G, dg ((fun g ↦ (g,y)) ⁻¹' W) = dg T :=
    fun y ↦ measure_preimage_mul_right dg y T
  simp_rw [he]
  rw [lintegral_const,Measure.restrict_apply_univ]

variable [dg.IsInvInvariant] {U : Set G}

/-- A density whose restrictions transform correctly on overlaps is
proportional to Haar throughout a single chart. -/
theorem local_unique (hu : MeasurableSet U) (hd : 0 < dg U) (hn : 0 < ν U)
    (h : ∀ g S T, MeasurableSet S → MeasurableSet T → S ⊆ U → T ⊆ U →
      ν (((fun y ↦ g * y) ⁻¹' T) ∩ S) = ν (((fun y ↦ g⁻¹ * y) ⁻¹' S) ∩ T)) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ dg.restrict U = c • ν.restrict U := by
  have hi (S T : Set G) (hs : MeasurableSet S) (ht : MeasurableSet T)
      (hsu : S ⊆ U) (htu : T ⊆ U) : dg T * ν S = dg S * ν T := by
    rw [← translate_integral dg ν S T ht,← translate_integral dg ν T S hs,
      ← lintegral_inv_eq_self (μ := dg) (fun g ↦ ν (((fun y ↦ g * y) ⁻¹' S) ∩ T))]
    exact lintegral_congr fun g ↦ h g S T hs ht hsu htu
  obtain ⟨S,hs,hsu,hs₀,hs₁⟩ := Measure.exists_subset_measure_lt_top hu hn
  let c := dg S / ν S
  have h' : dg.restrict U = c • ν.restrict U := by
    ext1 W hw
    rw [Measure.restrict_apply hw,smul_apply,Measure.restrict_apply hw,smul_eq_mul,
      show c = dg S / ν S from rfl,mul_comm (dg S / ν S),← mul_div_assoc,mul_comm _ (dg S), ENNReal.eq_div_iff hs₀.ne' hs₁.ne,
      mul_comm (ν S)]
    exact hi S _ hs (hw.inter hu) hsu inter_subset_right
  obtain ⟨T,ht,htu,ht₀,ht₁⟩ := Measure.exists_subset_measure_lt_top hu hd
  have e : dg T = c * ν T := by
    have e' := congrArg (fun d : Measure G ↦ d T) h'
    simpa only [Measure.restrict_apply ht,inter_eq_left.mpr htu,smul_apply,smul_eq_mul] using e'
  rw [e] at ht₀ ht₁
  exact ⟨c,left_ne_zero_of_mul ht₀.ne',
    (ENNReal.mul_lt_top_iff.mp ht₁).resolve_right (by simp [left_ne_zero_of_mul ht₀.ne',
      right_ne_zero_of_mul ht₀.ne']) |>.1.ne, h'⟩

end Local

namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableEq G]
    (P : Chart G E) (μ : Measure E) [μ.IsAddHaarMeasure] (w : E → ℝ)

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableInv G] [MeasurableMul₂ G]
  [μ.IsAddHaarMeasure] in
theorem supported : (P.volumeForm μ w).restrict (P.F '' P.D) = P.volumeForm μ w := by
  ext1 S hs
  rw [Measure.restrict_apply hs,P.volumeForm_apply μ w _ (hs.inter P.target),
    P.volumeForm_apply μ w _ hs]
  congr 2
  ext x
  exact ⟨fun h ↦ ⟨h.1,h.2.1⟩,fun h ↦ ⟨h.1,h.2,mem_image_of_mem _ h.1⟩⟩

theorem local_haar (dg : Measure G) [SigmaFinite dg] [dg.IsMulRightInvariant] [dg.IsInvInvariant]
    (hd : 0 < μ P.D) (ho : 0 < dg (P.F '' P.D)) (hm : Measurable w)
    (hp : ∀ x ∈ P.D, 0 < w x)
    (hw : ∀ g x, x ∈ overlap P.F P.D g →
      |(P.deriv g x).det| * w (change P.F P.B g x) = w x) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ dg.restrict (P.F '' P.D) = c • P.volumeForm μ w := by
  have : SigmaFinite (P.volumeForm μ w) := P.sigma μ w
  rw [← P.supported μ w]
  refine local_unique dg _ P.target ho ?_ ?_
  · rw [P.volumeForm_apply μ w _ P.target,
      inter_eq_left.mpr (show P.D ⊆ P.F ⁻¹' (P.F '' P.D) from subset_preimage_image _ _),
      lintegral_pos_iff_support hm.ennreal_ofReal]
    exact lt_of_lt_of_le hd (by
      rw [Measure.restrict_apply (measurableSet_support hm.ennreal_ofReal)]
      exact measure_mono fun x hx ↦ ⟨(ENNReal.ofReal_pos.mpr (hp x hx)).ne',hx⟩)
  intro g S T hs ht hsu htu
  let V := ((fun y ↦ g⁻¹ * y) ⁻¹' S) ∩ T
  have hv : MeasurableSet V := (hs.preimage (measurable_const.mul measurable_id)).inter ht
  have h₁ : P.D ∩ P.F ⁻¹' (((fun y ↦ g * y) ⁻¹' T) ∩ S) =
      overlap P.F P.D g ∩ (fun y ↦ g * P.F y) ⁻¹' V := by
    ext x
    simp only [V,overlap,mem_inter_iff,mem_preimage,inv_mul_cancel_left]
    exact ⟨fun h ↦ ⟨⟨h.1,htu h.2.1⟩,h.2.2,h.2.1⟩,fun h ↦ ⟨h.1.1,h.2.2,h.2.1⟩⟩
  have h₂ : P.D ∩ P.F ⁻¹' V = overlap P.F P.D g⁻¹ ∩ P.F ⁻¹' V := by
    ext x
    exact ⟨fun h ↦ ⟨⟨h.1,hsu h.2.1⟩,h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩
  rw [P.volumeForm_apply μ w _ ((ht.preimage (show Measurable (fun x : G ↦ g*x) from measurable_const.mul measurable_id)).inter hs),
    P.volumeForm_apply μ w V hv,h₁,h₂]
  exact P.overlap_change μ w hw g V hv

end Chart
end BMSZ.Analysis.Polar
