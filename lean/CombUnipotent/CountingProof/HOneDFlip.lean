import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A simple reflection reverses the sign. -/
theorem lengthSign_simple (i : B) (z : W) :
    lengthSign cs (cs.simple i * z) = -lengthSign cs z := by
  unfold lengthSign
  have h := cs.length_simple_mul z i
  by_cases h' : cs.length (cs.simple i * z) = cs.length z + 1
  · rw [h', pow_succ]
    ring
  · have h'' : cs.length z = cs.length (cs.simple i * z) + 1 := by omega
    rw [h'', pow_succ]
    ring

end BMSZ.Counting.Hecke
