import CombUnipotent.CountingProof.HeckeCells

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The complex sign is quadratic. -/
theorem complexSign_square (x : W) : complexSign cs x * complexSign cs x = 1 := by
  unfold complexSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

end BMSZ.Counting.Hecke
