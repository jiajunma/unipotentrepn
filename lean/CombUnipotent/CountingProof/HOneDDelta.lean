import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDFixed

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The subtracted diagonal is bar invariant. -/
theorem signed_delta_fixed (b y t : W) :
    LaurentPolynomial.invert (R := ℤ) (if y = t * b then lengthSign cs t else 0) =
      (if y = t * b then lengthSign cs t else 0) := by
  by_cases h : y = t * b
  · rw [if_pos h]
    exact lengthSign_fixed cs t
  · rw [if_neg h]
    exact map_zero _

end BMSZ.Counting.Hecke
