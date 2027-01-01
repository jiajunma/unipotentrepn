import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneBarAdd
import CombUnipotent.CountingProof.HOneBarZero

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Bar sends a negative vector to a negative vector. -/
theorem bar_neg (f : Regular W) : bar cs (-f) = -bar cs f := by
  have h : bar cs (-f) + bar cs f = 0 := by
    rw [← bar_add cs, neg_add_cancel, bar_zero cs]
  calc
    bar cs (-f) = (bar cs (-f) + bar cs f) + -bar cs f := (add_neg_cancel_right _ _).symm
    _ = 0 + -bar cs f := by rw [h]
    _ = -bar cs f := zero_add _

end BMSZ.Counting.Hecke
