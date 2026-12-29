import CombUnipotent.Annihilator.FiniteWeyl
import Mathlib.GroupTheory.OrderOfElement

/-! # Finite order and the boundary of the Cartan product
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- A finite-order Weyl transformation cannot have a nonzero displacement
fixed by itself. -/
theorem fixed_displacement (w : R.weyl) (μ z : B.Weight)
    (h : w.val μ = μ + z) (hz : w.val z = z) : z = 0 := by
  haveI := R.finite_weyl
  have hpow (k : ℕ) : (w^k).val μ = μ + k • z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change w.val ((w^k).val μ) = _
      rw [ih, map_add, map_nsmul, h, hz, succ_nsmul]
      abel
  have hn : (orderOf w : ℂ) ≠ 0 := by exact_mod_cast (orderOf_pos w).ne'
  have he := hpow (orderOf w)
  rw [pow_orderOf_eq_one, ← Nat.cast_smul_eq_nsmul ℂ] at he
  have he' : μ + (orderOf w : ℂ) • z = μ + 0 := he.symm.trans (add_zero μ).symm
  exact (smul_eq_zero.mp (add_left_cancel he')).resolve_left hn

/-- In the boundary case of the Cartan product the two roots are proportional. -/
theorem product_four (a b : R.positive)
    (h : a.val (R.coroot b.val) * b.val (R.coroot a.val) = 4) :
    (2 : ℂ) • a.val = a.val (R.coroot b.val) • b.val := by
  let z := (2 : ℂ) • a.val - a.val (R.coroot b.val) • b.val
  have ha : z (R.coroot a.val) = 0 := by
    simp only [z, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, R.pair _ a.prop, h]
    norm_num
  have hb : z (R.coroot b.val) = 0 := by
    simp only [z, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, R.pair _ b.prop]
    ring
  apply sub_eq_zero.mp
  apply R.fixed_displacement (R.reflection a * R.reflection b) a.val
  · change R.reflect a (R.reflect b a.val) = a.val + z
    rw [R.reflect_apply, R.reflect_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, R.pair _ a.prop, h, show (2:ℂ) - 4 = -2 by norm_num, neg_smul]
    dsimp [z]
    abel
  · change R.reflect a (R.reflect b z) = z
    rw [R.reflect_apply b, hb, zero_smul, sub_zero, R.reflect_apply, ha, zero_smul, sub_zero]

end BMSZ.Counting.Continuation.AV.Flag.Roots
