import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Strict powers of a difference. -/
theorem strictPowers_sub {p q : Scalars} (hp : StrictPowers p) (hq : StrictPowers q) : StrictPowers (p - q) := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hp n hn, hq n hn, sub_zero]

end BMSZ.Counting.Hecke
