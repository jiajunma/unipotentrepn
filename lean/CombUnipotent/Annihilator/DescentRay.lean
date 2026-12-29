import CombUnipotent.Annihilator.DescentPositive
import CombUnipotent.Annihilator.WallCoroot
import CombUnipotent.Annihilator.FullWeights

/-! # A dominant integral ray tangent to exactly the prescribed integral wall
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem wall_ray (lam : B.Weight) (a : R.positive) (ha : R.simpleIntegral lam a) :
    ∃ y ∈ R.fullWeights.Q, y (R.coroot a.val) = 0 ∧
      ∀ b : R.positive, R.integral lam b.val → b ≠ a → 1 ≤ (y (R.coroot b.val)).re := by
  let x := ∑ b ∈ R.positive, b
  have hx : x ∈ R.fullWeights.Q := R.fullWeights.roots R.positive_sum_mem
  refine ⟨x+R.reflect a x,R.fullWeights.Q.add_mem hx
    (R.fullWeights.stable (R.reflection a) x hx),?_,?_⟩
  · rw [LinearMap.add_apply,R.reflect_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,R.pair _ a.prop]
    ring
  intro b hb hne
  have hp := R.integral_positive lam a b ha hb hne
  have h : R.reflect a x (R.coroot b.val) = x (R.coroot (R.reflect a b.val)) := by
    have ht := R.coroot_sign a b ⟨_,hp⟩ 1 (by norm_num) (by rw [one_smul]) x
    simpa only [one_mul] using ht
  rw [LinearMap.add_apply,h,Complex.add_re]
  have h1 : 1 ≤ (x (R.coroot b.val)).re := R.positive_sum_pair b
  have h2 : 1 ≤ (x (R.coroot (R.reflect a b.val))).re := R.positive_sum_pair ⟨_,hp⟩
  linarith

end BMSZ.Counting.Continuation.AV.Flag.Roots
