import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePInterchange
import CombUnipotent.CountingProof.HOnePRightOne
import CombUnipotent.CountingProof.HOnePUnit

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Right multiplication by a simple basis element. -/
theorem product_simple_right (f : Regular W) (i : B) :
    product cs f (standard (cs.simple i)) = actRight cs i f := by
  rw [← actRight_one cs i, product_actRight cs f i (standard 1), product_one cs f]

end BMSZ.Counting.Hecke
