import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVAct
import CombUnipotent.CountingProof.HOneVRow

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Read a descent row of the shifted generator. -/
theorem shifted_descent (i : B) (f : Regular W) (z : W) (hz : cs.length (cs.simple i * z) < cs.length z) :
    shifted cs i f z = f (cs.simple i * z) + (LaurentPolynomial.T (-1) : Scalars) * f z := by
  rw [shifted_apply cs, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    actLeft_entry cs, if_pos hz]
  unfold parameter
  ring

end BMSZ.Counting.Hecke
