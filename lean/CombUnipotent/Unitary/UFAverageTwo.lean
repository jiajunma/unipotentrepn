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

/-- Two derivative directions have the same comparison term. -/
theorem frequency_average_two (A B C L D : W →ₗ[ℂ] W) (Q : W → W) (M r : ℝ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hA : ∀ y, ‖A y‖ ≤ M * ‖y‖) (hB : ∀ y, ‖B y‖ ≤ M * ‖y‖) (hC : ∀ y, ‖C y‖ ≤ M * ‖y‖) (hR : ∀ y, ‖A (L y) - Complex.I • B y‖ ≤ r * ‖y‖) (hS : ∀ y, ‖A (D y) - Complex.I • C y‖ ≤ r * ‖y‖) (hLC : ∀ y, ‖L (C y) - Q y‖ ≤ r * ‖y‖) (hDB : ∀ y, ‖D (B y) - Q y‖ ≤ r * ‖y‖) (x : W) : ‖B (C x) - C (B x)‖ ≤ 4 * M * r * ‖x‖ := by
  rw [← frequency_average_norm]
  have h1 := frequency_average_step A B L C Q M r hM hr hA hC hR hLC x
  have h2 := frequency_average_step A C D B Q M r hM hr hA hB hS hDB x
  have ht := dist_triangle (Complex.I • B (C x)) (A (Q x)) (Complex.I • C (B x))
  simp only [dist_eq_norm] at ht
  rw [norm_sub_rev (A (Q x)) (Complex.I • C (B x))] at ht
  calc
    ‖Complex.I • B (C x) - Complex.I • C (B x)‖
        ≤ ‖Complex.I • B (C x) - A (Q x)‖ + ‖Complex.I • C (B x) - A (Q x)‖ := ht
    _ ≤ 2 * M * r * ‖x‖ + 2 * M * r * ‖x‖ := add_le_add h1 h2
    _ = 4 * M * r * ‖x‖ := by ring

end BMSZ.Theory.Paper.JAMS
