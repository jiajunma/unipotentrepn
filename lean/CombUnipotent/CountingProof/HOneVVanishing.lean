import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVHigh
import CombUnipotent.CountingProof.HOneVMaxBar
import CombUnipotent.CountingProof.HOneVFixed

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A fixed vector with only strict powers vanishes. -/
theorem bar_strict_zero {f : Regular W} (hb : bar cs f = f) (hp : ∀ z, StrictPowers (f z)) : f = 0 := by
  by_contra h
  obtain ⟨z, hz, hm⟩ := regular_maximal cs h
  have hbar := bar_maximal cs hz hm
  rw [hb] at hbar
  have hzero : f z = 0 := strictPowers_fixed (hp z) hbar.symm
  exact Finsupp.mem_support_iff.mp hz hzero

end BMSZ.Counting.Hecke
