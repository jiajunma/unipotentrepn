import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Scalar derivatives and the square of a truncated weight -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Filter Topology
open scoped ComplexConjugate

theorem conjugate_derivative (f : ℝ → ℂ) (a : ℂ) (t : ℝ) (h : HasDerivAt f a t) :
    HasDerivAt (fun s ↦ conj (f s)) (conj a) t := by exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

theorem cutoff_support (u v e d : ℝ) (hd : 0 < d) (hu : 0 ≤ u) (he : 0 ≤ e) (hle : e ≤ 1)
    (h : |v - u| ≤ e * u) (hx : u < d / 2) :
    max (v - d) 0 = 0 ∧ max (u - d) 0 = 0 := by
  have h1 : v - u ≤ e * u := (abs_le.mp h).2
  have h2 : e * u ≤ u := mul_le_of_le_one_left hu hle
  constructor
  · apply max_eq_right
    linarith
  · apply max_eq_right
    linarith

end BMSZ.Theory.Paper.JAMS.Minimal
