import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Signed pairing on the left for scalar multiples. -/
theorem signedPair_smul_left [Fintype W] (b : W) (p : Scalars) (f h : Regular W) : signedPair cs b (p • f) h = p * signedPair cs b f h := by
  unfold signedPair
  simp only [Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring

end BMSZ.Counting.Hecke
