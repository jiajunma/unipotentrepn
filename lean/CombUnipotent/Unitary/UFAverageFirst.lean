import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFAverageNorm
import CombUnipotent.Unitary.UFAverageStep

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

/-- The first average commutes with each companion up to the common error. -/
theorem frequency_average_first (A B L : W →ₗ[ℂ] W) (M r : ℝ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hA : ∀ y, ‖A y‖ ≤ M * ‖y‖) (hR : ∀ y, ‖A (L y) - Complex.I • B y‖ ≤ r * ‖y‖) (hL : ∀ y, ‖L (A y) - Complex.I • B y‖ ≤ r * ‖y‖) (x : W) : ‖B (A x) - A (B x)‖ ≤ 4 * M * r * ‖x‖ := by
  have h := frequency_average_step A B L A (fun y => Complex.I • B y) M r hM hr hA hA hR hL x
  simp only [map_smul, frequency_average_norm] at h
  refine h.trans ?_
  have hnonneg : 0 ≤ M * r * ‖x‖ :=
    mul_nonneg (mul_nonneg hM hr) (norm_nonneg x)
  nlinarith

end BMSZ.Theory.Paper.JAMS
