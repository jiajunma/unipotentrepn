import CombUnipotent.Annihilator.VermaNegative
import CombUnipotent.Annihilator.IntegerSlices
import CombUnipotent.Annihilator.RootSeparation

/-! # Nonzero primitive vectors on an infinite sequence of parallel parameters
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

open StringOperator

theorem infinite_primitive (a : R.simples) (b : R.positive) (hne : b ≠ a.val)
    (hc : R.integralPrimitive ⟨_, R.simple_preserves a b hne⟩)
    (ν : B.Weight) (k : ℕ) (hk : ν (R.coroot b.val) = (k : ℂ) + 1) :
    ∃ (d : B.Weight) (t : ℕ → ℂ), Function.Injective t ∧
      ∀ n, R.primitiveIn (ν + t n • d) (ν + t n • d - ((k : ℂ) + 1) • b.val) := by
  obtain ⟨d,hda,hdb⟩ := parallel_slice
    (Dual.eval ℂ B.h (R.coroot a.val.val)) (Dual.eval ℂ B.h (R.coroot b.val))
    a.val.val b.val (R.pair _ a.val.prop) (R.pair _ b.prop)
    (R.product_ne_of_ne _ _ (Ne.symm hne))
  change d (R.coroot a.val.val) = 1 at hda
  change d (R.coroot b.val) = 0 at hdb
  obtain ⟨z,hz⟩ := R.root_integer b a.val
  obtain ⟨t,ht,h⟩ := integer_slices (ν (R.coroot a.val.val)) z k
  refine ⟨d,t,ht,?_⟩
  intro n
  obtain ⟨m,r,hm,hr⟩ := h n
  have hb : (ν + t n • d) (R.coroot b.val) = (k : ℂ) + 1 := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, hk, hdb, smul_zero, add_zero]
  have ha : (ν + t n • d) (R.coroot a.val.val) = ν (R.coroot a.val.val) + t n := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, hda, smul_eq_mul, mul_one]
  have hh : R.reflect b (ν + t n • d) (R.coroot a.val.val) = -((r : ℂ) + 1) := by
    rw [R.reflect_apply, LinearMap.sub_apply, LinearMap.smul_apply, ha, hb, hz, smul_eq_mul]
    exact hr
  have g := R.negative_step a b _ rfl hc _ k m r hb (ha.trans hm) hh
  rwa [R.reflect_apply,hb] at g

end BMSZ.Counting.Continuation.AV.Flag.Roots
