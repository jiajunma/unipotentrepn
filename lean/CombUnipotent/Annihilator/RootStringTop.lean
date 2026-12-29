import CombUnipotent.Annihilator.RootStringWeight

/-! # Primitive vectors above a given nonzero weight vector
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem commute_powers (E F : End ℂ V) (x : V) (he : E x = 0) (hc : ∀ n : ℕ, (E * F - F * E) ((F^n) x) = 0) (k : ℕ) :
  E ((F^k) x) = 0 := by
  induction k with
  | zero => simpa using he
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h := hc k
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, sub_eq_zero] at h
    rw [h, ih, map_zero]

end BMSZ.Counting.Continuation.AV.StringOperator
