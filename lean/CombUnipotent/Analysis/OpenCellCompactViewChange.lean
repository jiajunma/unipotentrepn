import CombUnipotent.Analysis.OpenCellCompactWittClassicalPaper

/-! # A jointly measurable change of compact representatives -/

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

/-- A jointly measurable lift of the right action on a compact quotient.
The individual lifts carry the exact Jacobian law. -/
structure Shift (P : Subgroup J) (i : K →* J) (dk : Measure K) [MeasurableSpace J] where
  action : J → Change dk
  relation : ∀ g k, i k * g * (i ((action g).move k))⁻¹ ∈ P
  meas : Measurable (fun x : J × K ↦ (action x.1).move x.2)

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
theorem Flag.borel_shift : Nonempty (Shift P i dk) := by
  obtain ⟨s,h,hs⟩ := section_exists (R.projection.comp R.compact) R.onto
  let a (g : J) : Change dk :=
    ⟨move p i s g,fun k ↦ δ (i k*g),move_meas R h g,
      (R.multiplier.comp (R.compact.mul continuous_const)).measurable.coe_nnreal_real,
      fun k ↦ NNReal.coe_pos.mpr (R.positive _),by
        simpa only [ENNReal.coe_nnreal_eq] using change R hm dk dj hs h g⟩
  refine ⟨a,fun g k ↦ (R.quotient _ _).mp (move_projection R hs g k).symm,?_⟩
  exact ((residual_meas R h).comp measurable_snd).mul
    (h.comp (R.projection.comp ((R.compact.comp continuous_snd).mul continuous_fst)).measurable)

end Iwasawa

end Compact
end BMSZ.Analysis.OpenCell
