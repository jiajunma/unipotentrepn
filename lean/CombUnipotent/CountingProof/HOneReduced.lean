import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Reduced multiplication in the normalized regular representation. -/
theorem reduced_multiplication {l k : List B} (hl : cs.IsReduced l) (hk : cs.IsReduced k)
    (he : cs.wordProd l = cs.wordProd k) :
    OAI.KLInvariance.Hecke.leftWord cs parameter l =
      OAI.KLInvariance.Hecke.leftWord cs parameter k ∧
    OAI.KLInvariance.Hecke.leftWord cs parameter l (standard 1) = standard (cs.wordProd l) := by
  constructor
  · exact OAI.KLInvariance.Hecke.leftWord_independent cs parameter hl hk he
  · simpa only [standard] using
      (OAI.KLInvariance.Hecke.leftWord_one cs parameter hl)

end BMSZ.Counting.Hecke
