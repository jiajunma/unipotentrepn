import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Left lengths on inverses are right lengths. -/
theorem left_length_inverse (cs : CoxeterSystem M W) (i : B) (x : W) : cs.length (cs.simple i * x⁻¹) = cs.length (x * cs.simple i) := by
  simpa only [mul_inv_rev, cs.inv_simple] using cs.length_inv (x * cs.simple i)

end BMSZ.Counting.Hecke
