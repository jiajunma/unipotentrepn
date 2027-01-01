import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDStrictSign
import CombUnipotent.CountingProof.HOneDStrictMul
import CombUnipotent.CountingProof.HOneDNeg
import CombUnipotent.CountingProof.HOneVPositive

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Off-diagonal products have strict powers. -/
theorem canonical_cross (y t a z : W) (hne : ¬ (a = y ∧ z = t)) : StrictPowers (lengthSign cs z * canonical cs y a * canonical cs t z) := by
  rw [mul_assoc]
  apply strictPowers_sign cs z
  by_cases h : a = y
  · have hzt : z ≠ t := by
      intro hzt
      exact hne ⟨h, hzt⟩
    rw [mul_comm (canonical cs y a) (canonical cs t z)]
    exact strictPowers_mul (canonical_strict cs t z hzt)
      (canonical_negative cs y a)
  · exact strictPowers_mul (canonical_strict cs y a h)
      (canonical_negative cs t z)

end BMSZ.Counting.Hecke
