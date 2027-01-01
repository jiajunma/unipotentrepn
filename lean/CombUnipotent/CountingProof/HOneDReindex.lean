import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Change the summation index by a simple reflection. -/
theorem simple_sum [Fintype W] (i : B) (F : W → Scalars) : (∑ z : W, F (cs.simple i * z)) = ∑ z : W, F z := by
  exact Equiv.sum_comp (Equiv.mulLeft (cs.simple i)) (fun z => F z)

end BMSZ.Counting.Hecke
