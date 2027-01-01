import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Signed pairing on the left for differences. -/
theorem signedPair_sub_left [Fintype W] (b : W) (f g h : Regular W) : signedPair cs b (f - g) h = signedPair cs b f h - signedPair cs b g h := by
  simp only [signedPair, Finsupp.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

end BMSZ.Counting.Hecke
