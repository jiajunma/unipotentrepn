import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Left translation by the longest element twice. -/
theorem longest_twice {b : W} (hb : cs.IsLongest b) (x : W) : b * (b * x) = x := by
  rw [← mul_assoc, hb.mul_self, one_mul]

end BMSZ.Counting.Hecke
