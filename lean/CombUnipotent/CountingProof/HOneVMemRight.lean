import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Membership in the right correction set. -/
theorem mem_rightDescentSet (cs : CoxeterSystem M W) (i : B) (x z : W) : z ∈ rightDescentSet cs i x ↔ BruhatLE cs z x ∧ cs.length (z * cs.simple i) < cs.length z := by
  rw [rightDescentSet, Finset.mem_filter, mem_lowerFinset cs x z]

end BMSZ.Counting.Hecke
