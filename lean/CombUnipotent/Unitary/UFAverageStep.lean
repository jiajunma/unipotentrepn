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

/-- Add the two errors composing only with bounded maps. -/
theorem frequency_average_step (A B L T : W →ₗ[ℂ] W) (Q : W → W) (M r : ℝ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hA : ∀ y, ‖A y‖ ≤ M * ‖y‖) (hT : ∀ y, ‖T y‖ ≤ M * ‖y‖) (hR : ∀ y, ‖A (L y) - Complex.I • B y‖ ≤ r * ‖y‖) (hTQ : ∀ y, ‖L (T y) - Q y‖ ≤ r * ‖y‖) (x : W) :
    ‖Complex.I • B (T x) - A (Q x)‖ ≤ 2 * M * r * ‖x‖ := by
  have h1 : ‖Complex.I • B (T x) - A (L (T x))‖ ≤ r * (M * ‖x‖) := by
    rw [norm_sub_rev]
    exact (hR (T x)).trans (mul_le_mul_of_nonneg_left (hT x) hr)
  have h2 : ‖A (L (T x)) - A (Q x)‖ ≤ M * (r * ‖x‖) := by
    rw [← map_sub]
    exact (hA _).trans (mul_le_mul_of_nonneg_left (hTQ x) hM)
  calc
    ‖Complex.I • B (T x) - A (Q x)‖ =
        dist (Complex.I • B (T x)) (A (Q x)) := (dist_eq_norm _ _).symm
    _ ≤ dist (Complex.I • B (T x)) (A (L (T x))) +
        dist (A (L (T x))) (A (Q x)) := dist_triangle _ _ _
    _ = ‖Complex.I • B (T x) - A (L (T x))‖ +
        ‖A (L (T x)) - A (Q x)‖ := by rw [dist_eq_norm, dist_eq_norm]
    _ ≤ r * (M * ‖x‖) + M * (r * ‖x‖) := add_le_add h1 h2
    _ = 2 * M * r * ‖x‖ := by ring

end BMSZ.Theory.Paper.JAMS
