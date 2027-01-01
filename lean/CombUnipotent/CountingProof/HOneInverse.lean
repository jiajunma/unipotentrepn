import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The H1 two-sided inverse formula. -/
theorem inverse_generator (i : B) :
    actLeft cs i * (actLeft cs i + (T 1 - T (-1) : Scalars) • 1) = 1 ∧
      (actLeft cs i + (T 1 - T (-1) : Scalars) • 1) * actLeft cs i = 1 := by
  have hscalar : (T 1 - T (-1) : Scalars) = -parameter := by
    unfold parameter
    rw [neg_sub]
  have hInv : OAI.KLInvariance.Hecke.leftInv cs parameter i =
      actLeft cs i + (T 1 - T (-1) : Scalars) • 1 := by
    unfold OAI.KLInvariance.Hecke.leftInv actLeft
    rw [hscalar]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self]
    simp only [neg_smul, sub_eq_add_neg]
  constructor
  · rw [← hInv]
    simpa only [actLeft] using
      OAI.KLInvariance.Hecke.left_mul_leftInv cs parameter i
  · rw [← hInv]
    simpa only [actLeft] using
      OAI.KLInvariance.Hecke.leftInv_mul_left cs parameter i

end BMSZ.Counting.Hecke
