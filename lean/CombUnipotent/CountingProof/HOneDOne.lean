import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The sign at the identity. -/
theorem lengthSign_one : lengthSign cs 1 = 1 := by
  unfold lengthSign
  rw [cs.length_one, pow_zero]

end BMSZ.Counting.Hecke
