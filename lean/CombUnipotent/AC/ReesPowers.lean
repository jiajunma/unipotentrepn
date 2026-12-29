import CombUnipotent.AC.ReesAxis

/-! # Powers of a parameter on the quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M) (I : Submodule R M)

theorem power_quotient (h : I ≤ I.comap f) (n : ℕ) (x : M) :
  ((I.mapQ I f h) ^ n) (I.mkQ x) = I.mkQ ((f ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih] <;> rfl

end BMSZ.AC.Rees
