import CombUnipotent.Analysis.OpenCellCompactSiegelProper

/-! # Right translation of left Haar on the actual Siegel stabilizer -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)
namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)

def blocks : ParabolicScale.Blocks P D.levi D.rad where
  q := S.coord
  L := S.left
  R p := D.right (S.A p)
  C := S.change
  action A Y := D.change A Y
  act_cont _ := D.change_continuous.clm_apply continuous_const
  l_cont := D.left_continuous.comp S.coord_cont.fst
  c_cont := D.change_continuous.comp S.coord_cont.fst
  cont := S.coord_cont
  open_range := S.open_range
  l_mul p u := Prod.ext (Subtype.ext (S.top_mul p u).symm) (S.shear_mul p u).symm
  r_mul p u := Prod.ext (Subtype.ext (S.top_mul u p).symm)
    ((add_comm _ _).trans (S.shear_mul u p).symm)
  balanced p := D.balance (S.A p)

variable [MeasurableSpace P] [BorelSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P]
  [SecondCountableTopology P] [T2Space P] (dp : Measure P) [dp.IsHaarMeasure]

include dp in
theorem modular (p : P) :
    Measure.modularCharacter p = Real.nnabs (D.change (S.A p)).det := by
  obtain ⟨U,hu,hn,hs⟩ := S.proper_local
  exact S.blocks.modular dp hu hn hs p

theorem right_shift (p : P) {f : P → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (x*p) ∂dp) =
      ENNReal.ofReal |(D.change (S.A p)).det| * ∫⁻ x, f x ∂dp := by
  rw [ParabolicScale.right_shift dp p hf,S.modular dp p]
  congr 1
  rw [← Real.coe_nnabs,ENNReal.ofReal_coe_nnreal]

end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
