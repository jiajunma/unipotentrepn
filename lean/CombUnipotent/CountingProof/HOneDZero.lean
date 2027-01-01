import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Pairing with zero. -/
theorem signedPair_zero [Fintype W] (b : W) (f : Regular W) : signedPair cs b f 0 = 0 := by
  unfold signedPair
  simp only [Finsupp.zero_apply, mul_zero, Finset.sum_const_zero]

end BMSZ.Counting.Hecke
