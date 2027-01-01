import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneDDual

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Specialized inversion over the complex numbers. -/
theorem complex_pairing [Fintype W] {b : W} (hb : cs.IsLongest b) (y u : W) : columnDot (complexDual cs b u) (complexColumn cs y) = if y = u then (1 : ℂ) else 0 := by
  have h := congrArg (fun n : ℤ => (n : ℂ)) (dual_column_pairing cs hb y u)
  unfold columnDot complexDual complexColumn
  by_cases hyu : y = u
  · rw [if_pos hyu] at h ⊢
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_one] using h
  · rw [if_neg hyu] at h ⊢
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using h

end BMSZ.Counting.Hecke
