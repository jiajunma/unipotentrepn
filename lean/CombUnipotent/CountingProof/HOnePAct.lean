import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePLeft
import CombUnipotent.CountingProof.HOnePAssoc

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Left operator on the first factor. -/
theorem product_actLeft (i : B) (f g : Regular W) :
    product cs (actLeft cs i f) g = actLeft cs i (product cs f g) := by
  rw [← product_simple_left cs i]
  exact product_assoc cs (standard (cs.simple i)) f g

end BMSZ.Counting.Hecke
