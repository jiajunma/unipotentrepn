import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVShift

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A negative shift of a strict coefficient. -/
theorem monomial_negative {p : Scalars} (hp : StrictPowers p) (n : ℤ) (hn : n ≤ 0) :
    ((LaurentPolynomial.T (-1) : Scalars) * p).coeff n = if n = 0 then p.coeff 1 else 0 := by
  rw [monomial_coeff]
  by_cases h : n = 0
  · subst n
    simp
  · rw [if_neg h]
    apply hp
    omega

end BMSZ.Counting.Hecke
