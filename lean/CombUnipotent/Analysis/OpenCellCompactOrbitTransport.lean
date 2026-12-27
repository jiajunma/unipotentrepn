import CombUnipotent.Analysis.OpenCellCompactAmbient

/-! # Determining the open-orbit density by transitivity and Tonelli -/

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

/-- The transformation law of a density on a homogeneous open cell.
The ambient compact maps need not satisfy an action law before projection. -/
structure OrbitTransport (dk : Measure K) (dz : Measure T)
    (closed : K → Ω) (cell : T → Ω) (w : Ω → ℝ≥0) (A : T → Change dk) : Prop where
  left : Measurable closed
  right : Measurable cell
  weight : Measurable w
  full : ∀ᵐ k ∂dk, ∃ z, closed k = cell z
  joint : Measurable fun p : T × K ↦ closed ((A p.1).move p.2)
  translate : ∀ z, ∃ α, MeasurePreserving α dz dz ∧
    ∀ k, closed k = cell z → ∀ t, closed ((A t).move k) = cell (α t)
  reverse : ∃ β, MeasurePreserving β dz dz ∧
    ∀ t k, closed ((A (β t)).move ((A t).move k)) = closed k
  factor : ∀ k, (∃ z, closed k = cell z) → ∀ t,
    (w (closed ((A t).move k)) : ℝ) = (A t).jac k * w (closed k)

namespace OrbitTransport
variable (O : OrbitTransport dk dz closed cell w A)
include O

theorem average (F : Ω → ℝ≥0∞) (hf : Measurable F) (k)
    (hk : ∃ z, closed k = cell z) :
    (∫⁻ t, F (closed ((A t).move k)) ∂dz) = ∫⁻ z, F (cell z) ∂dz := by
  obtain ⟨z,hz⟩ := hk
  obtain ⟨α,hα,e⟩ := O.translate z
  simp_rw [e k hz]
  exact hα.lintegral_comp (hf.comp O.right)

theorem mass : Measurable fun x ↦ (w x : ℝ≥0∞) := by
  simp only [ENNReal.coe_nnreal_eq]
  exact O.weight.coe_nnreal_real.ennreal_ofReal

theorem swap (F : Ω → ℝ≥0∞) (hf : Measurable F)
    (t t' : T) (he : ∀ k, closed ((A t').move ((A t).move k)) = closed k) :
    (∫⁻ k, (w (closed ((A t).move k)) : ℝ≥0∞) * F (closed k) ∂dk) =
      ∫⁻ k, (w (closed ((A t').move k)) : ℝ≥0∞) * F (closed ((A t').move k)) ∂dk := by
  let f := fun k ↦ (w (closed ((A t').move k)) : ℝ≥0∞) * F (closed ((A t').move k))
  have h : Measurable f := (O.mass.mul hf).comp (O.left.comp (A t').meas)
  have hu := lintegral_map (μ := dk.withDensity (fun k ↦ ENNReal.ofReal ((A t).jac k)))
    h (A t).meas
  rw [(A t).push,lintegral_withDensity_eq_lintegral_mul _ (A t).measJac.ennreal_ofReal
    (g := fun k ↦ f ((A t).move k)) (h.comp (A t).meas)] at hu
  apply Eq.trans _ hu.symm
  apply lintegral_congr_ae
  filter_upwards [O.full] with k hk
  simp only [Pi.mul_apply,f,he,ENNReal.coe_nnreal_eq,O.factor k hk,
    ENNReal.ofReal_mul ((A t).pos k).le,mul_assoc]

variable [SFinite dk] [SFinite dz]

theorem tonelli (F : Ω → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ k, F (closed k) ∂dk) * (∫⁻ z, (w (cell z) : ℝ≥0∞) ∂dz) =
      (∫⁻ z, (w (cell z) : ℝ≥0∞) * F (cell z) ∂dz) * dk Set.univ := by
  obtain ⟨β,hβ,he⟩ := O.reverse
  let u := fun t k ↦ (w (closed ((A t).move k)) : ℝ≥0∞) * F (closed k)
  let v := fun t k ↦ (w (closed ((A (β t)).move k)) : ℝ≥0∞) * F (closed ((A (β t)).move k))
  have hu : Measurable (Function.uncurry u) :=
    (O.mass.comp O.joint).mul (hf.comp (O.left.comp measurable_snd))
  have hv : Measurable (Function.uncurry v) :=
    ((O.mass.mul hf).comp O.joint).comp
      ((hβ.measurable.comp measurable_fst).prodMk measurable_snd)
  calc
    _ = ∫⁻ k, ∫⁻ t, u t k ∂dz ∂dk := by
      rw [← lintegral_mul_const _ (f := fun k ↦ F (closed k)) (hf.comp O.left)]
      apply lintegral_congr_ae
      filter_upwards [O.full] with k hk
      have hm : Measurable fun t ↦ (w (closed ((A t).move k)) : ℝ≥0∞) :=
        (O.mass.comp O.joint).comp (measurable_id.prodMk measurable_const)
      unfold u
      rw [lintegral_mul_const _ hm,O.average _ O.mass k hk,mul_comm]
    _ = ∫⁻ t, ∫⁻ k, u t k ∂dk ∂dz := (lintegral_lintegral_swap hu.aemeasurable).symm
    _ = ∫⁻ t, ∫⁻ k, v t k ∂dk ∂dz := lintegral_congr fun t ↦ O.swap F hf t _ (he t)
    _ = ∫⁻ k, ∫⁻ t, v t k ∂dz ∂dk := lintegral_lintegral_swap hv.aemeasurable
    _ = _ := by
      rw [← lintegral_const (μ := dk)]
      apply lintegral_congr_ae
      filter_upwards [O.full] with k hk
      let g := fun x ↦ (w x : ℝ≥0∞) * F x
      have hm : Measurable g := O.mass.mul hf
      have hm' : Measurable fun t ↦ g (closed ((A t).move k)) :=
        (hm.comp O.joint).comp (measurable_id.prodMk measurable_const)
      exact (hβ.lintegral_comp hm').trans (O.average g hm k hk)

end OrbitTransport

end Compact
end BMSZ.Analysis.OpenCell
