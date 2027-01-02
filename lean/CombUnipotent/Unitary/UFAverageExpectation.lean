import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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

/-- A quarter bound gives a positive first expectation. -/
theorem frequency_average_expectation (x z : W) (hx : ‖x‖ = 1) (hz : ‖z - x‖ ≤ 1 / 4) :
    3 / 4 ≤ (⟪z,x⟫_ℂ).re := by
  have h := (Complex.abs_re_le_norm (⟪z - x, x⟫_ℂ)).trans
    (norm_inner_le_norm (𝕜 := ℂ) (z - x) x)
  have hbound : |(⟪z - x, x⟫_ℂ).re| ≤ 1 / 4 := by
    calc
      |(⟪z - x, x⟫_ℂ).re| ≤ ‖z - x‖ * ‖x‖ := h
      _ = ‖z - x‖ := by rw [hx, mul_one]
      _ ≤ 1 / 4 := hz
  have hself : (⟪x, x⟫_ℂ).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]
    norm_num
  have hre : (⟪z - x, x⟫_ℂ).re = (⟪z, x⟫_ℂ).re - 1 := by
    rw [inner_sub_left, Complex.sub_re, hself]
  have hlow := (abs_le.mp hbound).1
  rw [hre] at hlow
  linarith

end BMSZ.Theory.Paper.JAMS
