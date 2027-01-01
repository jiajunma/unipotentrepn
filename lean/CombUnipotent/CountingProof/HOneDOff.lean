import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDReindex
import CombUnipotent.CountingProof.HOneDFlip

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Opposite off-diagonal entries in the signed form. -/
theorem signed_off_diagonal [Fintype W] (b : W) (i : B) (f g : Regular W) :
    (∑ z : W, lengthSign cs z * f (cs.simple i * (z * b)) * g z) =
      -(∑ z : W, lengthSign cs z * f (z * b) * g (cs.simple i * z)) := by
  classical
  rw [← simple_sum cs i (fun z =>
    lengthSign cs z * f (cs.simple i * (z * b)) * g z)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro z hz
  have harg : cs.simple i * ((cs.simple i * z) * b) = z * b := by
    rw [mul_assoc, cs.simple_mul_simple_cancel_left (w := z * b) i]
  rw [lengthSign_simple, harg]
  simp only [neg_mul]

end BMSZ.Counting.Hecke
