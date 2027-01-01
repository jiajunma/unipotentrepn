import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVStd
import CombUnipotent.CountingProof.HOneVDiag
import CombUnipotent.CountingProof.HOneVSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The error relative to the leading vector has smaller support. -/
theorem canonical_tail_support (x z : W) (h : z ∈ (standard x - canonical cs x).support) :
    cs.length z < cs.length x := by
  have hne : (standard x - canonical cs x) z ≠ 0 := Finsupp.mem_support_iff.mp h
  rw [Finsupp.sub_apply] at hne
  by_cases hzx : z = x
  · subst z
    exfalso
    apply hne
    rw [standard_entry, if_pos rfl, canonical_diagonal cs x, sub_self]
  · by_cases hb : BruhatLE cs z x
    · exact length_lt_of_bruhat_ne cs hb hzx
    · exfalso
      apply hne
      have hxz : x ≠ z := Ne.symm hzx
      rw [standard_entry, if_neg hxz, canonical_support cs x z hb, sub_self]

end BMSZ.Counting.Hecke
