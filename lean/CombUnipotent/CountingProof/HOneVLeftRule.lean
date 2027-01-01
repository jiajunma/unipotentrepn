import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVSimpleProd
import CombUnipotent.CountingProof.HOneVAscentMul
import CombUnipotent.CountingProof.HOneVDescent

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Simple multiplication on the left in the canonical family. -/
theorem canonical_left (i : B) (x : W) :
    product cs (canonical cs (cs.simple i)) (canonical cs x) =
      if cs.length x < cs.length (cs.simple i * x) then
        canonical cs (cs.simple i * x) + correction cs i x (canonical cs x) (canonical cs)
      else (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : Scalars) • canonical cs x := by
  rw [canonical_simple_product]
  by_cases h : cs.length x < cs.length (cs.simple i * x)
  · rw [if_pos h]
    exact canonical_ascent cs i x h
  · rw [if_neg h]
    apply canonical_descent cs i x
    have hlen := cs.length_simple_mul x i
    omega

end BMSZ.Counting.Hecke
