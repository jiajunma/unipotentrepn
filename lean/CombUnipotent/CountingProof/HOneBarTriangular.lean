import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneBarColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Unitriangular inverse columns for strong Bruhat order. -/
theorem bar_triangular (y : W) :
    bar cs (standard y) y = 1 ∧
    ∀ x, ¬ OAI.KLInvariance.BruhatLE cs x y → bar cs (standard y) x = 0 := by
  constructor
  · rw [bar_standard]
    exact OAI.KLInvariance.Hecke.barBasis_diagonal cs parameter y
  · intro x hxy
    rw [bar_standard]
    exact OAI.KLInvariance.Hecke.barBasis_zero cs parameter x y hxy

end BMSZ.Counting.Hecke
