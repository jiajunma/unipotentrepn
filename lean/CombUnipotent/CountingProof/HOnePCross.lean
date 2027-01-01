import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePRight
import CombUnipotent.CountingProof.HOnePLeft
import CombUnipotent.CountingProof.HOnePAssoc

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The two multiplications by a simple element agree at the middle factor. -/
theorem product_cross (i : B) (f g : Regular W) :
    product cs (actRight cs i f) g = product cs f (actLeft cs i g) := by
  rw [← product_simple_right cs f i,
    product_assoc cs f (standard (cs.simple i)) g,
    product_simple_left cs]

end BMSZ.Counting.Hecke
