import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Complex.Basic

/-! # The compact action preserves a fixed Laurent coefficient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module ℂ X] (J : Submodule ℂ (ℤ → X))

theorem laurent_compact (K : End ℂ X)
    (h : ∀ z ∈ J, (fun i : ℤ ↦ K (z i)) ∈ J)
    (n : ℤ) (x : X) (hx : (fun i : ℤ ↦ if i = n then x else 0) ∈ J) :
  (fun i : ℤ ↦ if i = n then K x else 0) ∈ J := by
  have heq : (fun i : ℤ ↦ K (if i = n then x else 0)) =
      (fun i : ℤ ↦ if i = n then K x else 0) := by
    funext i
    by_cases hi : i = n <;> simp [hi, map_zero]
  rw [← heq]
  exact h _ hx

end BMSZ.AC.Rees
