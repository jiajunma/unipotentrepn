import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

open Set BMSZ.Analysis.SectionTen.HarishChandra
variable {G K₀ E I : Type} [Group G] [Group K₀] [TopologicalSpace K₀]
  [IsTopologicalGroup K₀] [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- The reciprocal radius gives a quarter of the original norm. -/
theorem frequency_path_quarter (R a b c : ℝ) (hR : 1 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a ≤ 1 / (4*R)) (hl : b ≤ R*c) : a*b ≤ c / 4 := by
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hmul : a * b ≤ 1 / (4 * R) * (R * c) :=
    mul_le_mul hs hl hb (by positivity)
  calc
    a * b ≤ 1 / (4 * R) * (R * c) := hmul
    _ = c / 4 := by
      rw [div_mul_eq_mul_div, one_mul, mul_comm (4 : ℝ), mul_div_mul_left c 4 hr.ne']

end BMSZ.Theory.Paper.JAMS
