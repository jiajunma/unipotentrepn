import CombUnipotent.LeviExtension.LineEvaluation
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Upper bound of a finite homogeneous sum -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module

/-- Orthogonality implies that the higher components of a finite reconstruction vanish. -/
theorem pieces_truncate {Y : Type} [AddCommGroup Y] [Module ℂ Y] (F : ℕ → End ℂ Y)
    (hp : ∀ m n y, F m (F n y) = if m = n then F n y else 0)
    {n : ℕ} {y : Y} (h : ∑ i ∈ Finset.range n, F i y = y) {i : ℕ} (hi : n ≤ i) :
  F i y = 0 := by
  classical
  calc
    F i y = F i (∑ j ∈ Finset.range n, F j y) := congrArg (F i) h.symm
    _ = ∑ j ∈ Finset.range n, F i (F j y) := by rw [map_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hp, if_neg (Nat.ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hj) hi))]

end BMSZ.Theory.LeviExtension.CompactLift
