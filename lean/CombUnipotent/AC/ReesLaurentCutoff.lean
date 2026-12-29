import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Complex.Basic

/-! # The zero layer below the degree bound of a Laurent lattice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module ℂ X] (J : Submodule ℂ (ℤ → X))

theorem laurent_cutoff (b : ℤ)
    (h : ∀ z ∈ J, ∀ i ≤ b, z i = 0)
    (n : ℤ) (x : X) (hx : (fun i : ℤ ↦ if i = n then x else 0) ∈ J) (hn : n ≤ b) :
  x = 0 := by
  simpa using h _ hx n hn

end BMSZ.AC.Rees
