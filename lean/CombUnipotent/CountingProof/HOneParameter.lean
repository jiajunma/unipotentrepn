import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inverting the variable negates the H1 coefficient. -/
theorem parameter_invert : LaurentPolynomial.invert parameter = -parameter := by
  unfold parameter
  rw [map_sub, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T]
  simp only [neg_neg]
  abel

end BMSZ.Counting.Hecke
