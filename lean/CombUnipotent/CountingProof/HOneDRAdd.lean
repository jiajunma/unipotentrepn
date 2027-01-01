import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Signed pairing on the right for sums. -/
theorem signedPair_add_right [Fintype W] (b : W) (f g h : Regular W) :
    signedPair cs b h (f + g) = signedPair cs b h f + signedPair cs b h g := by
  unfold signedPair
  simp only [Finsupp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

end BMSZ.Counting.Hecke
