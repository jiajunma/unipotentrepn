import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Membership in the correction set. -/
theorem mem_descentSet (i : B) (x z : W) :
    z ∈ descentSet cs i x ↔
      BruhatLE cs z x ∧ cs.length (cs.simple i * z) < cs.length z := by
  rw [descentSet, Finset.mem_filter, mem_lowerFinset cs x z]

end BMSZ.Counting.Hecke
