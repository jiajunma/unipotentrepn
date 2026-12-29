import CombUnipotent.Annihilator.OrePowers
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Basic.Complex.Basic

/-! # Transport of powers into the cyclic span of a descendant
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem power_into {A : Type} [Ring A] [Algebra ℂ A] (d : A →ₐ[ℂ] End ℂ V)
  (f : A) (hf : ∀ a : A, ∃ k : ℕ, (fun z : A ↦ f*z-z*f)^[k] a = 0)
  (v : V) (n : ℕ) (a : A) :
  ∃ j : ℕ, ∃ b : A, ((d f)^j) (d a v) = d b (((d f)^n) v) := by
  obtain ⟨k, hk⟩ := hf a
  obtain ⟨b, hb⟩ := OrePowers.divide f k a hk n
  refine ⟨k + n, b, ?_⟩
  have h := congrArg (fun z : A ↦ d z v) hb
  simpa only [map_mul, map_pow, Module.End.mul_apply] using h

end BMSZ.Counting.Continuation.AV.StringOperator
