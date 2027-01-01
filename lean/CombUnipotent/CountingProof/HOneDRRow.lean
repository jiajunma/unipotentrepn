import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneVRow

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The two terms from the second slot. -/
theorem signed_right_row [Fintype W] (b : W) (i : B) (f g : Regular W) :
    signedPair cs b f (actLeft cs i g) =
      (∑ z : W, lengthSign cs z * f (z * b) * g (cs.simple i * z)) +
        ∑ z : W, lengthSign cs z * f (z * b) *
          (if cs.length (cs.simple i * z) < cs.length z then parameter * g z else 0) := by
  unfold signedPair
  simp only [actLeft_entry, mul_add, Finset.sum_add_distrib]

end BMSZ.Counting.Hecke
