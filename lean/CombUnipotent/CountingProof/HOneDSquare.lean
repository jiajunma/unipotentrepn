import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The length sign squares to one. -/
theorem lengthSign_square (z : W) : lengthSign cs z * lengthSign cs z = 1 := by
  unfold lengthSign
  rw [← pow_add, ← two_mul, pow_mul]
  rw [show (-1 : Scalars) ^ 2 = 1 by norm_num, one_pow]

end BMSZ.Counting.Hecke
