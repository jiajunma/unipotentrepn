import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVHigh
import CombUnipotent.CountingProof.HOneVMaxLC

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Linear independence of the canonical family. -/
theorem canonical_independent : LinearIndependent Scalars (canonical cs) := by
  rw [linearIndependent_iff]
  intro f h
  by_contra hf
  obtain ⟨z, hz, hm⟩ := regular_maximal cs hf
  have hzero : f z = 0 := by
    rw [← column_maximal cs hz hm, h, Finsupp.zero_apply]
  exact (Finsupp.mem_support_iff.mp hz) hzero

end BMSZ.Counting.Hecke
