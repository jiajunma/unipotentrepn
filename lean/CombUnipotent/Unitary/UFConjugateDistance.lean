import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {G V ι : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι]

/-- The absolute value of a real frequency is the model norm. -/
theorem frequency_conjugate_distance (v x : V) (r : ℝ) (hv : ‖v‖ = 1) : ‖‖x‖ - |r|‖ ≤ ‖x - (Complex.I * ((r) : ℂ)) • v‖ := by
  have h := abs_norm_sub_norm_le x ((Complex.I * ((r) : ℂ)) • v)
  have hnorm : ‖(Complex.I * ((r) : ℂ)) • v‖ = |r| := by
    rw [norm_smul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hv, one_mul, mul_one]
  rw [hnorm] at h
  simpa only [Real.norm_eq_abs] using h

end BMSZ.Theory.Paper.JAMS
