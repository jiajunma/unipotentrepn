import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneVRow

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The two terms from the first slot. -/
theorem signed_left_row [Fintype W] (b : W) (i : B) (f g : Regular W) :
    signedPair cs b (actLeft cs i f) g =
      (∑ z : W, lengthSign cs z * f (cs.simple i * (z * b)) * g z) +
        ∑ z : W, lengthSign cs z * (if cs.length (cs.simple i * (z * b)) < cs.length (z * b) then parameter * f (z * b) else 0) * g z := by
  simp only [signedPair, actLeft_entry, mul_add, add_mul, Finset.sum_add_distrib]

end BMSZ.Counting.Hecke
