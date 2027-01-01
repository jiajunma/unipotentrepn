import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePCommute
import CombUnipotent.CountingProof.HOnePExt
import CombUnipotent.CountingProof.HOnePUnit
import CombUnipotent.CountingProof.HOnePLeftOne
import CombUnipotent.CountingProof.HOneCommute

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Left multiplication by a simple basis element. -/
theorem product_simple_left (i : B) :
    product cs (standard (cs.simple i)) = actLeft cs i := by
  apply multiplier_ext cs
  · intro j
    exact product_commute_right cs (standard (cs.simple i)) j
  · intro j
    exact left_right cs i j
  · rw [product_one, actLeft_one]

end BMSZ.Counting.Hecke
