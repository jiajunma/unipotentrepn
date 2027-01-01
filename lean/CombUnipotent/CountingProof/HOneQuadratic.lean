import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical
local notation "T" => (LaurentPolynomial.T (R := ℤ))

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The quadratic relation in Laurent normalization. -/
theorem quadratic (i : B) :
    actLeft cs i * actLeft cs i = 1 + (T (-1) - T 1) • actLeft cs i := by
  exact OAI.KLInvariance.Hecke.left_quadratic cs parameter i

end BMSZ.Counting.Hecke
