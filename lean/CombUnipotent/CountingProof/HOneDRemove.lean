import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDCross
import CombUnipotent.CountingProof.HOneVDiag
import CombUnipotent.CountingProof.HOneVZero

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Remove the possible leading term at one index. -/
theorem signed_remove (b y t z : W) : StrictPowers (lengthSign cs z * canonical cs y (z * b) * canonical cs t z - (if z = t then (if y = t * b then lengthSign cs t else 0) else 0)) := by
  classical
  by_cases hzt : z = t
  · subst z
    by_cases hyt : y = t * b
    · subst y
      have h1 : canonical cs (t * b) (t * b) = 1 := canonical_diagonal cs (t * b)
      have h2 : canonical cs t t = 1 := canonical_diagonal cs t
      rw [if_pos rfl, if_pos rfl, h1, h2, mul_one, mul_one, sub_self]
      exact strictPowers_zero
    · rw [if_pos rfl, if_neg hyt, sub_zero]
      exact canonical_cross cs y t (t * b) t (fun h => hyt h.1.symm)
  · rw [if_neg hzt, sub_zero]
    exact canonical_cross cs y t (z * b) z (fun h => hzt h.2)

end BMSZ.Counting.Hecke
