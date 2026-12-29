import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Comparison estimates for the singular mode equation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Set Filter Topology
open scoped RealInnerProductSpace

theorem weighted_monotone (u d : ℝ → ℝ) (a b C : ℝ) (hd : ∀ t ∈ Icc a b, HasDerivAt u (d t) t)
    (hb : ∀ t ∈ Icc a b, 0 ≤ C * u t + d t) :
    MonotoneOn (fun t ↦ Real.exp (C * t) * u t) (Icc a b) := by
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivAt (fun t ↦ Real.exp (C * t) * u t)
        (Real.exp (C * t) * (C * u t + d t)) t := by
    intro t ht
    convert (((hasDerivAt_id' t).const_mul C).exp.mul (hd t ht)) using 1 <;> ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (f' := fun t ↦ Real.exp (C * t) * (C * u t + d t))
  all_goals
    intro t ht
    first
    | exact (hderiv t ht).continuousAt.continuousWithinAt
    | exact (hderiv t (interior_subset ht)).hasDerivWithinAt
    | exact mul_nonneg (Real.exp_pos _).le (hb t (interior_subset ht))

end BMSZ.Theory.Paper.JAMS.RankTwo
