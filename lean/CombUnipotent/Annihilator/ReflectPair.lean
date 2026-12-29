import CombUnipotent.Annihilator.SignedReflection
import CombUnipotent.Annihilator.SimpleSigns

/-! # Coroot and shifted-parameter transport through a simple wall
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem reflect_negative_pair (a : R.positive) (ν : B.Weight) :
    R.reflect a ν (R.coroot a.val) = -ν (R.coroot a.val) := by
  rw [R.reflect_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    R.pair _ a.prop,smul_eq_mul]
  ring

theorem reflect_transport (a b c : R.positive) (he : R.reflect a b.val = c.val)
    (ν : B.Weight) :
    R.reflect a ν (R.coroot c.val) = ν (R.coroot b.val) ∧
      R.reflect c (R.reflect a ν) = R.reflect a (R.reflect b ν) := by
  have hi : R.reflect a (R.reflect a ν) = ν := (R.reflect a).symm_apply_apply ν
  have eq := R.coroot_sign a b c 1 (by simp) (by rw [he, one_smul]) (R.reflect a ν)
  rw [hi, one_mul] at eq
  refine ⟨eq.symm,?_⟩
  rw [R.reflect_apply c, R.reflect_apply b, map_sub, map_smul, he, eq]

end BMSZ.Counting.Continuation.AV.Flag.Roots
