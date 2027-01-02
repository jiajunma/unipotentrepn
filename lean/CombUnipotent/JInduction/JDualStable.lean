import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.Passage

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- An invariant subspace of a simple representation is zero or full. -/
theorem right_dual_stable (U : Representation ℂ G X) (hU : U.IsIrreducible) (W : Submodule ℂ X) (hw : ∀ g : G, ∀ x ∈ W, U g x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  letI := hU
  let S : Subrepresentation U := ⟨W, fun g x hx => hw g x hx⟩
  rcases eq_bot_or_eq_top S with hS | hS
  · left
    exact congrArg (fun s : Subrepresentation U => s.toSubmodule) hS
  · right
    exact congrArg (fun s : Subrepresentation U => s.toSubmodule) hS

end BMSZ.Counting.JInduction
