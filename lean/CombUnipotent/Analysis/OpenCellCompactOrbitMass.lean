import CombUnipotent.Analysis.OpenCellCompactOrbitTransport

/-! # The normalization of Haar measures on the open orbit -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {K T Ω : Type*} [MeasurableSpace K] [MeasurableSpace T] [MeasurableSpace Ω]
  {dk : Measure K} {dz : Measure T} {closed : K → Ω} {cell : T → Ω}
  {w : Ω → ℝ≥0} {A : T → Change dk}
namespace OrbitTransport
variable (O : OrbitTransport dk dz closed cell w A) [IsFiniteMeasure dk] [SFinite dz]
include O

theorem normalized (hk : dk Set.univ ≠ 0)
    (h : (∫⁻ z, (w (cell z) : ℝ≥0∞) ∂dz) = dk Set.univ) :
    dk.map closed = (dz.withDensity (fun z ↦ (w (cell z) : ℝ≥0∞))).map cell := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf O.left,lintegral_map hf O.right,
    lintegral_withDensity_eq_lintegral_mul dz (f := fun z ↦ (w (cell z) : ℝ≥0∞))
      (O.mass.comp O.right) (g := fun z ↦ f (cell z)) (hf.comp O.right)]
  apply (ENNReal.mul_left_inj hk (measure_ne_top _ _)).mp
  simpa only [h,Pi.mul_apply] using O.tonelli _ hf

/-- A single finite, positive patch with finite lift suffices. No
integrability of the open-cell Jacobian is assumed. -/
theorem finite (hk : dk Set.univ ≠ 0) (hw : ∀ z, 0 < w (cell z))
    {D : Set Ω} (hd : MeasurableSet D) (hp : dz (cell ⁻¹' D) ≠ 0)
    (hf : dz (cell ⁻¹' D) ≠ ⊤) :
    (∫⁻ z, (w (cell z) : ℝ≥0∞) ∂dz) ≠ 0 ∧
      (∫⁻ z, (w (cell z) : ℝ≥0∞) ∂dz) ≠ ⊤ := by
  let F := D.indicator (fun y ↦ (w y : ℝ≥0∞)⁻¹)
  have hF : Measurable F := O.mass.inv.indicator hd
  have e : (fun z ↦ (w (cell z) : ℝ≥0∞) * F (cell z)) = (cell ⁻¹' D).indicator 1 := by
    ext1 z
    by_cases h : cell z ∈ D
    · have hn : (w (cell z) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hw z).ne'
      rw [show (w (cell z) : ℝ≥0∞) * F (cell z) = 1 by
        simp only [F,Set.indicator_of_mem h,ENNReal.mul_inv_cancel hn ENNReal.coe_ne_top]]
      exact (Set.indicator_of_mem (show z ∈ cell ⁻¹' D from h) (1 : T → ℝ≥0∞)).symm
    · simp [F,h]
  have h := O.tonelli F hF
  rw [e,lintegral_indicator_one (O.right hd)] at h
  have hn := mul_ne_zero hp hk
  have ht := ENNReal.mul_ne_top hf (measure_ne_top dk Set.univ)
  rw [← h] at hn ht
  exact ⟨(mul_ne_zero_iff.mp hn).2,fun hh ↦ ht (ENNReal.mul_eq_top.mpr
    (.inl ⟨(mul_ne_zero_iff.mp hn).1,hh⟩))⟩

theorem rescale (hk : dk Set.univ ≠ 0)
    (h : (∫⁻ z, (w (cell z) : ℝ≥0∞) ∂dz) ≠ 0)
    (h' : (∫⁻ z, (w (cell z) : ℝ≥0∞) ∂dz) ≠ ⊤) :
    ∃ c : ℝ≥0, 0 < c ∧
      dk.map closed = ((c • dz).withDensity (fun z ↦ (w (cell z) : ℝ≥0∞))).map cell := by
  let m := ∫⁻ z, (w (cell z) : ℝ≥0∞) ∂dz
  let c := (dk Set.univ / m).toNNReal
  have hc : (c : ℝ≥0∞) = dk Set.univ / m :=
    ENNReal.coe_toNNReal (ENNReal.div_ne_top (measure_ne_top _ _) h)
  have hp : (0 : ℝ≥0∞) < c := hc.symm ▸ ENNReal.div_pos hk h'
  refine ⟨c,by exact_mod_cast hp,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf O.left,lintegral_map hf O.right,
    lintegral_withDensity_eq_lintegral_mul _ (f := fun z ↦ (w (cell z) : ℝ≥0∞))
      (O.mass.comp O.right) (g := fun z ↦ f (cell z)) (hf.comp O.right),lintegral_smul_measure,
    ENNReal.smul_def,smul_eq_mul,hc]
  apply (ENNReal.mul_left_inj h h').mp
  rw [mul_comm (dk Set.univ / m),mul_assoc,ENNReal.div_mul_cancel h h']
  exact O.tonelli _ hf

end OrbitTransport

end Compact
end BMSZ.Analysis.OpenCell
