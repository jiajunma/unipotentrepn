import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Basic.Complex.Basic

/-! # Weight shift along powers of a root operator
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem string_weight (H F : End ℂ V) (lam μ : ℂ)
    (hc : ∀ x : V, H (F x) = F (H x) + μ • F x)
    (v : V) (hv : H v = lam • v) (n : ℕ) :
    H ((F^n) v) = (lam + (n : ℂ) * μ) • ((F^n) v) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, hc, ih, map_smul, ← add_smul,
      Nat.cast_succ, add_mul, one_mul, add_assoc]

end BMSZ.Counting.Continuation.AV.StringOperator
