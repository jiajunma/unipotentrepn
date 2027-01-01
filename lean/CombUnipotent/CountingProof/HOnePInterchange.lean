import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePCommute

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Left and right multiplication commute on vectors. -/
theorem product_actRight (f : Regular W) (i : B) (g : Regular W) :
    product cs f (actRight cs i g) = actRight cs i (product cs f g) := by
  exact congrArg (fun T : Module.End Scalars (Regular W) => T g)
    (product_commute_right cs f i).eq

end BMSZ.Counting.Hecke
