import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Complementary lengths and signs. -/
theorem lengthSign_longest {b : W} (hb : cs.IsLongest b) (x : W) :
    lengthSign cs (b * x) * lengthSign cs x = lengthSign cs b := by
  unfold lengthSign
  rw [← pow_add, hb.length_mul_left_add_length x]

end BMSZ.Counting.Hecke
