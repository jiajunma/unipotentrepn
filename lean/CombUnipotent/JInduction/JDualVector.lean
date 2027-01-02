import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.Passage

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- A simple representation has a nonzero vector. -/
theorem right_dual_vector (U : Representation ℂ G X) (hU : U.IsIrreducible) : ∃ x : X, x ≠ 0 := by
  letI : U.IsIrreducible := hU
  letI : Nontrivial U.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) U.asModule
  have hx : Nontrivial X := U.asModuleEquiv.injective.nontrivial
  letI : Nontrivial X := hx
  exact exists_ne (0 : X)

end BMSZ.Counting.JInduction
