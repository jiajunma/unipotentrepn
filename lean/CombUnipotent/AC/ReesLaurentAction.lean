import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Complex.Basic

/-! # The scaled Lie action raises each Laurent coefficient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module ℂ X] (J : Submodule ℂ (ℤ → X))

theorem laurent_operator (D : End ℂ X)
    (h : ∀ z ∈ J, (fun i : ℤ ↦ D (z (i-1))) ∈ J)
    (n : ℤ) (x : X) (hx : (fun i : ℤ ↦ if i = n then x else 0) ∈ J) :
  (fun i : ℤ ↦ if i = n+1 then D x else 0) ∈ J := by
  have heq : (fun i : ℤ ↦ D (if i - 1 = n then x else 0)) = (fun i : ℤ ↦ if i = n + 1 then D x else 0) := by
    funext i
    by_cases hi : i - 1 = n
    · have hi' : i = n + 1 := sub_eq_iff_eq_add.mp hi
      simp [hi']
    · have hi' : i ≠ n + 1 := fun heq' => hi (sub_eq_iff_eq_add.mpr heq')
      simp [hi, hi']
  rw [← heq]
  exact h _ hx

end BMSZ.AC.Rees
