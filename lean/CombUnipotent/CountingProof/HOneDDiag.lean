import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDRev

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Exactly one diagonal term contributes. -/
theorem signed_diagonal {b : W} (hb : cs.IsLongest b) (i : B) (z : W) (p q : Scalars) :
    lengthSign cs z * (if cs.length (cs.simple i * (z * b)) < cs.length (z * b) then parameter * p else 0) * q +
        lengthSign cs z * p * (if cs.length (cs.simple i * z) < cs.length z then parameter * q else 0) =
      parameter * (lengthSign cs z * p * q) := by
  by_cases h : cs.length (cs.simple i * z) < cs.length z
  · have h' : ¬ cs.length (cs.simple i * (z * b)) < cs.length (z * b) := by
      intro hA
      exact (descent_complement cs hb i z).mp hA h
    rw [if_neg h', if_pos h]
    ring
  · have h' : cs.length (cs.simple i * (z * b)) < cs.length (z * b) :=
      (descent_complement cs hb i z).mpr h
    rw [if_pos h', if_neg h]
    ring

end BMSZ.Counting.Hecke
