import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVAscentEq
import CombUnipotent.CountingProof.HOneVShiftTwice
import CombUnipotent.CountingProof.HOneVEigenSum

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Pass from the ascent column to the descent eigenvalue. -/
theorem canonical_descent_step (i : B) (x : W) (hx : cs.length x < cs.length (cs.simple i * x))
    (h : ∀ z ∈ descentSet cs i x, shifted cs i (canonical cs z) =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : Scalars) • canonical cs z) :
    shifted cs i (canonical cs (cs.simple i * x)) =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : Scalars) •
        canonical cs (cs.simple i * x) := by
  rw [canonical_raised cs i x hx, map_sub, shifted_squared cs i,
    correction_shifted cs i x (canonical cs x) (canonical cs)
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : Scalars) h,
    smul_sub]

end BMSZ.Counting.Hecke
