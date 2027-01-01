import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A strict Laurent polynomial fixed by inversion vanishes. -/
theorem strictPowers_fixed {p : Scalars} (hp : StrictPowers p) (h : LaurentPolynomial.invert p = p) : p = 0 := by
  apply LaurentPolynomial.ext
  intro n
  by_cases hn : n ≤ 0
  · rw [hp n hn, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · have hnpos : 0 < n := not_le.mp hn
    have hneg : -n ≤ 0 := neg_nonpos.mpr hnpos.le
    rw [← h, LaurentPolynomial.invert_apply, hp (-n) hneg,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

end BMSZ.Counting.Hecke
