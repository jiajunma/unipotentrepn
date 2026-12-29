import CombUnipotent.Annihilator.RootAction
import CombUnipotent.Annihilator.CartanWeights
import CombUnipotent.Annihilator.StringShift

/-! # The singular vector on the first step beyond a simple string
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

open StringOperator

variable {D : LieData} {B : Flag D} (R : B.Roots)
variable {M : Fibre D.U} {δ : B.Weight} {v : M.V}

/-- The new possible highest weight is lower by a positive number of
copies of the simple root. No finite-dimensional hypothesis on the
representation is used. -/
theorem lower_power_weight (a : R.positive) {f : D.L} (hf : B.HasRoot (-a.val) f)
    (hx : v ∈ B.spaceAt M δ) (m : ℕ) :
    (M.d (D.gen f) ^ (m+1)) v ∈ B.spaceAt M (δ - ((m : ℂ) + 1) • a.val) := by
  intro H
  have w := string_weight (M.d (D.gen H.val)) (M.d (D.gen f)) (δ H)
    ((-a.val) H) (root_action M hf H) v (hx H) (m+1)
  simpa only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    Nat.cast_add, Nat.cast_one, smul_eq_mul, mul_neg, sub_eq_add_neg] using w

theorem lower_power_singular (a : R.simples) {e f : D.L}
    (he : B.HasRoot a.val.val e) (hf : B.HasRoot (-a.val.val) f)
    (hef : ⁅e,f⁆ = (R.coroot a.val.val).val)
    (hr : R.relations (δ + R.rho) ≤ PBW.relations M v)
    (hv : v ≠ 0) (m : ℕ) (hm : δ (R.coroot a.val.val) = (m : ℂ)) :
    ∀ (b : R.positive) (x : D.L), B.HasRoot b.val x →
      M.d (D.gen x) ((M.d (D.gen f) ^ (m+1)) v) = 0 := by
  intro b x hx
  by_cases ha : b = a.val
  · subst b
    obtain ⟨c, rfl⟩ := R.root_line a.val he hx
    have hw : v ∈ B.spaceAt M δ := by
      simpa only [add_sub_cancel_right] using R.highest_weight hr
    have hm' := hw (R.coroot a.val.val)
    rw [hm] at hm'
    have hs := (primitive_string (M.d (D.gen (R.coroot a.val.val).val))
      (M.d (D.gen e)) (M.d (D.gen f)) m v (pair_action M hef)
      (coroot_steps M R a.val he hf).2 hv (R.kills_highest hr a.val he) hm').2
    rw [map_smul, map_smul, LinearMap.smul_apply, hs, smul_zero]
  exact R.kills_off_simple hr a hf _ b ha hx

end BMSZ.Counting.Continuation.AV.Flag.Roots
