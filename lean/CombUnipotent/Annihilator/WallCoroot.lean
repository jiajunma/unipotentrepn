import CombUnipotent.Annihilator.VanishingRoots
import CombUnipotent.Annihilator.PositiveBracket

/-! # Transport of the coroot pairing when a positive root stays positive
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- Apply transport of the zero hyperplane to the sum of a point
and its reflection. The value two on the root fixes the scale. -/
theorem positive_transport (w : R.weyl) (a : R.positive) (hp : w.val a.val ∈ R.positive)
    (ν : B.Weight) : w.val ν (R.coroot (w.val a.val)) = ν (R.coroot a.val) := by
  let z := ν + R.reflect a ν
  have hz : z (R.coroot a.val) = 0 := by
    dsimp only [z]
    rw [R.reflect_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, R.pair _ a.prop]
    ring
  obtain ⟨b,hb,h⟩ := R.vanishing_image w z a hz
  have he : w.val a.val = b.val :=
    h.resolve_right (fun e ↦ R.neg_not_positive b (e ▸ hp))
  rw [← he] at hb
  dsimp only [z] at hb
  rw [R.reflect_apply, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, R.pair _ hp] at hb
  linear_combination hb / 2

theorem reflect_positive_image (w : R.weyl) (a : R.positive)
    (hp : w.val a.val ∈ R.positive) (ν : B.Weight) :
    R.reflect ⟨w.val a.val, hp⟩ (w.val ν) = (w * R.reflection a).val ν := by
  change R.reflect _ (w.val ν) = w.val (R.reflect a ν)
  rw [R.reflect_apply, R.reflect_apply, map_sub, map_smul]
  exact congrArg (fun t : ℂ ↦ w.val ν - t • w.val a.val) (R.positive_transport w a hp ν)

end BMSZ.Counting.Continuation.AV.Flag.Roots
