import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVMem
import CombUnipotent.CountingProof.HOneVMemRight
import CombUnipotent.CountingProof.HOneVInvLength
import CombUnipotent.CountingProof.HOneVInvIff

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The correction sets correspond by inversion. -/
theorem inverse_mem_descentSet (i : B) (x z : W) :
    z⁻¹ ∈ descentSet cs i x⁻¹ ↔ z ∈ rightDescentSet cs i x := by
  rw [mem_descentSet cs, mem_rightDescentSet cs, bruhat_inverse_iff cs,
    left_length_inverse cs, cs.length_inv]

end BMSZ.Counting.Hecke
