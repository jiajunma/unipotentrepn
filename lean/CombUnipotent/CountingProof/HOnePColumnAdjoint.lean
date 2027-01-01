import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePPairBasis
import CombUnipotent.CountingProof.HOneStandard

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The simple matrix is symmetric on a standard column. -/
theorem pairing_left_standard (i : B) (w : W) (f : Regular W) :
    pairing W (actLeft cs i (standard w)) f = pairing W (standard w) (actLeft cs i f) := by
  rw [(simple_action cs i w).1]
  rw [pairing_standard w (actLeft cs i f)]
  have hleft : actLeft cs i f w =
      f (cs.simple i * w) +
        if cs.length (cs.simple i * w) < cs.length w then
          parameter * f w else 0 := by
    exact OAI.KLInvariance.Hecke.left_coeff cs parameter i f w
  rw [hleft]
  by_cases h : cs.length (cs.simple i * w) < cs.length w
  · simp only [if_pos h, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, pairing_standard, parameter, smul_eq_mul]
  · simp only [if_neg h, add_zero, pairing_standard]

end BMSZ.Counting.Hecke
