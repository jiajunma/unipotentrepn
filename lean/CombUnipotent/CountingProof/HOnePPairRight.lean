import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePPairDelta

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The second basis argument reads the same coefficient. -/
theorem pairing_standard_right (f : Regular W) (w : W) : pairing W f (standard w) = f w := by
  induction f using Finsupp.induction_linear with
  | zero =>
      simp only [map_zero, LinearMap.zero_apply, Finsupp.zero_apply]
  | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy, Finsupp.add_apply]
  | single x c =>
      have h : (Finsupp.single x c : Regular W) = c • standard x := by
        simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.smul_single]
      conv_lhs => rw [h]
      rw [map_smul, LinearMap.smul_apply, pairing_delta, Finsupp.single_apply]
      by_cases hxw : x = w
      · subst x
        simp
      · simp [hxw, Ne.symm hxw]

end BMSZ.Counting.Hecke
