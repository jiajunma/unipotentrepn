import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Strict powers are closed under addition. -/
theorem strictPowers_add {p q : Scalars} (hp : StrictPowers p) (hq : StrictPowers q) :
    StrictPowers (p + q) := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp n hn, hq n hn, add_zero]

end BMSZ.Counting.Hecke
