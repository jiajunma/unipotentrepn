import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Complex.Basic

/-! # Raising one Laurent coefficient in the image of a graded lattice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module ℂ X] (J : Submodule ℂ (ℤ → X))

theorem laurent_raise
    (h : ∀ z ∈ J, (fun i : ℤ ↦ z (i-1)) ∈ J)
    (n : ℤ) (x : X) (hx : (fun i : ℤ ↦ if i = n then x else 0) ∈ J) :
  (fun i : ℤ ↦ if i = n+1 then x else 0) ∈ J := by
  simpa only [sub_eq_iff_eq_add] using h (fun i : ℤ ↦ if i = n then x else 0) hx

end BMSZ.AC.Rees
