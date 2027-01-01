import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVAct
import CombUnipotent.CountingProof.HOneQuadratic

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Quadratic identity after shifting by the variable. -/
theorem shifted_squared (i : B) (f : Regular W) :
    shifted cs i (shifted cs i f) =
      ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : Scalars)) • shifted cs i f := by
  have hq0 := congrArg (fun g : Module.End Scalars (Regular W) => g f) (quadratic cs i)
  have hq : actLeft cs i (actLeft cs i f) =
      f + (LaurentPolynomial.T (-1) - LaurentPolynomial.T 1 : Scalars) •
        actLeft cs i f := by
    change actLeft cs i (actLeft cs i f) =
      f + (LaurentPolynomial.T (-1) - LaurentPolynomial.T 1 : Scalars) •
        actLeft cs i f at hq0
    exact hq0
  have hst : (LaurentPolynomial.T (-1) : Scalars) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 by norm_num,
      LaurentPolynomial.T_zero]
  simp only [shifted_apply, map_add, map_smul]
  rw [hq]
  trans (((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : Scalars) •
      actLeft cs i f) +
    (LaurentPolynomial.T 1 * LaurentPolynomial.T 1 + 1 : Scalars) • f)
  · module
  · trans (((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : Scalars) •
        actLeft cs i f) +
      (LaurentPolynomial.T 1 * LaurentPolynomial.T 1 +
        LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 : Scalars) • f)
    · rw [hst]
    · module

end BMSZ.Counting.Hecke
