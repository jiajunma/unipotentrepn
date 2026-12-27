import CombUnipotent.Analysis.OpenCellCompactIwasawaFiber

/-! # Deriving the compact flag change of variables from Haar measures -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {J K Ω : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {P : Subgroup J} {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}
namespace Iwasawa
variable [IsTopologicalGroup J] [MeasurableSpace J] [BorelSpace J] [SecondCountableTopology J]
  [IsTopologicalGroup K] [BorelSpace K] [SecondCountableTopology K]
  (R : Flag P p i δ) {dp : Measure P}
  [dp.IsMulLeftInvariant] [SFinite dp] (hm : Modulus δ dp)
  (dk : Measure K) [dk.IsMulLeftInvariant] [dk.IsMulRightInvariant] [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  (dj : Measure J) [dj.IsMulLeftInvariant] [dj.IsMulRightInvariant] [SFinite dj]
include R
variable [T2Space J] [WeaklyLocallyCompactSpace J] [IsFiniteMeasureOnCompacts dj] [dj.IsOpenPosMeasure]
variable [CompactSpace K] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [IsFiniteMeasureOnCompacts dp] [dp.IsOpenPosMeasure]
  [T2Space K]
include hm dj

omit [T2Space K] in
theorem change {s : Ω → K} (hs : ∀ x, p (i (s x)) = x) (h : Measurable s) (g : J) :
    (dk.withDensity (fun k ↦ (δ (i k*g) : ℝ≥0∞))).map (move p i s g) = dk := by
  apply Measure.ext_of_lintegral
  intro f hf
  have e := quotient R hm dk dj g (average_meas R h dk hf)
  rw [lifted R hs h dk hf g] at e
  have e₁ := lifted R hs h dk hf (1 : J)
  simp only [mul_one,R.one,ENNReal.coe_one,one_mul,move_one] at e₁
  rw [e₁] at e
  rw [lintegral_map hf (move_meas R h g),
    lintegral_withDensity_eq_lintegral_mul _ (delta_meas R g)
      (g := fun k ↦ f (move p i s g k)) (hf.comp (move_meas R h g))]
  exact (ENNReal.mul_left_inj (isOpen_univ.measure_pos dk Set.univ_nonempty).ne'
    (measure_ne_top dk Set.univ)).mp e

theorem Flag.model : OrbitModel P p i δ dk := by
  obtain ⟨s,h,hs⟩ := section_exists (R.projection.comp R.compact) R.onto
  refine ⟨R.projection,R.quotient,R.compact,R.onto,R.multiplier,R.positive,R.one,
    R.covariant,fun g ↦ ?_⟩
  refine ⟨⟨move p i s g,fun k ↦ δ (i k*g),move_meas R h g,
    (R.multiplier.comp (R.compact.mul continuous_const)).measurable.coe_nnreal_real,
    fun k ↦ NNReal.coe_pos.mpr (R.positive _),?_⟩,fun k ↦ ⟨move_projection R hs g k,rfl⟩⟩
  simpa only [ENNReal.coe_nnreal_eq] using change R hm dk dj hs h g

end Iwasawa
end Compact
end BMSZ.Analysis.OpenCell
