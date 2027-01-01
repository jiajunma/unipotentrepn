import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneCBar
import CombUnipotent.CountingProof.HOneCSquare

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The H1 bar is an involution. -/
theorem bar_twice (v : Regular W) : bar cs (bar cs v) = v := by
  simp only [bar]
  rw [invertCoeffs_barLinear cs, invertCoeffs_twice, ← Module.End.mul_apply]
  simp [OAI.KLInvariance.Hecke.barLinear_inverse]

end BMSZ.Counting.Hecke
