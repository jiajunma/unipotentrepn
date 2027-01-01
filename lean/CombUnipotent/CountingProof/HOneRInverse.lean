import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneRSquare

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The explicit inverse acts on both sides of a right simple operator. -/
theorem right_inverse_generator (i : B) :
    actRight cs i * (actRight cs i - parameter • 1) = 1 ∧
      (actRight cs i - parameter • 1) * actRight cs i = 1 := by
  have hquad (v : Regular W) :
      actRight cs i (actRight cs i v) =
        v + parameter • actRight cs i v := by
    have h := DFunLike.congr_fun (right_quadratic cs i) v
    simpa only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self] using h
  constructor
  · apply LinearMap.ext
    intro v
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_sub, map_smul]
    rw [hquad v, add_sub_cancel_right]
  · apply LinearMap.ext
    intro v
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_sub, map_smul]
    rw [hquad v, add_sub_cancel_right]

end BMSZ.Counting.Hecke
