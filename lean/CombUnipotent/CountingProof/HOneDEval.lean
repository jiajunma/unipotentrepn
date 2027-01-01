import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDApply

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Evaluation of a signed term. -/
theorem atOne_signed_term (y u x b : W) :
    atOne (lengthSign cs u * lengthSign cs x * canonical cs y x *
      canonical cs (b * u) (b * x)) =
      dualColumn cs b u x * atOneColumn cs y x := by
  simp only [dualColumn, atOneColumn, map_mul, atOne_lengthSign]
  rw [pow_add]
  ring

end BMSZ.Counting.Hecke
