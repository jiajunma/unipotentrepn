import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The sign specialisation at one. -/
theorem atOne_lengthSign (z : W) : atOne (lengthSign cs z) = (-1 : ℤ) ^ cs.length z := by
  unfold lengthSign
  rw [map_pow, map_neg, map_one]

end BMSZ.Counting.Hecke
