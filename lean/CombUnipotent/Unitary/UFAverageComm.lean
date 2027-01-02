import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFAverageFirst
import CombUnipotent.Unitary.UFAverageTwo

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

/-- All pairs of indices satisfy the same commutator estimate on the invariant domain. -/
theorem frequency_average_comm (T : Option ι → W →ₗ[ℂ] W) (L : ι → W →ₗ[ℂ] W) (Q : ι → ι → W → W) (M r : ℝ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hT : ∀ j y, ‖T j y‖ ≤ M * ‖y‖) (hR : ∀ j y, ‖T none (L j y) - Complex.I • T (some j) y‖ ≤ r * ‖y‖) (hL : ∀ j y, ‖L j (T none y) - Complex.I • T (some j) y‖ ≤ r * ‖y‖) (hm : ∀ j k y, ‖L j (T (some k) y) - Q j k y‖ ≤ r * ‖y‖) (hq : ∀ j k y, Q j k y = Q k j y) (j k : Option ι) (x : W) : ‖T j (T k x) - T k (T j x)‖ ≤ 4 * M * r * ‖x‖ := by
  cases j with
  | none =>
      cases k with
      | none =>
          simp only [sub_self, norm_zero]
          positivity
      | some i =>
          rw [norm_sub_rev]
          exact frequency_average_first (T none) (T (some i)) (L i) M r hM hr
            (hT none) (hR i) (hL i) x
  | some i =>
      cases k with
      | none =>
          exact frequency_average_first (T none) (T (some i)) (L i) M r hM hr
            (hT none) (hR i) (hL i) x
      | some l =>
          refine frequency_average_two (T none) (T (some i)) (T (some l)) (L i) (L l)
            (Q i l) M r hM hr (hT none) (hT (some i)) (hT (some l)) (hR i) (hR l)
            (hm i l) ?_ x
          intro y
          rw [hq i l y]
          exact hm l i y

end BMSZ.Theory.Paper.JAMS
