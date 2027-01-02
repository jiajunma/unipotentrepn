import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Each ordered derivative word commutes with real scalar multiplication. -/
theorem frequency_output_linear (D : ι → W →ₗ[ℂ] W) (w : List ι) (x : W) (r : ℝ) : frequencyWord D w (r • x) = r • frequencyWord D w x := by
  rw [← Complex.coe_smul, ← Complex.coe_smul]
  unfold frequencyWord
  induction w with
  | nil => rfl
  | cons i w ih =>
      simp only [List.foldr_cons, LinearMap.comp_apply, map_smul, ih]

end BMSZ.Theory.Paper.JAMS
