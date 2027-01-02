import CombUnipotent.JInduction.Passage
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y Z : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- Every lift of a nonzero intertwiner is nonzero. -/
theorem cell_quotient_nonzero (A : Representation ℂ G X) (N : Subrepresentation A) (C : Representation ℂ G Z) (i : C.IntertwiningMap N.quotient) (hi : i ≠ 0) (j : C.IntertwiningMap A) (hj : ∀ z, N.toSubmodule.mkQ (j z) = i z) : j ≠ 0 := by
  intro h
  subst j
  apply hi
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  change i z = 0
  rw [← hj z]
  change N.toSubmodule.mkQ 0 = 0
  exact map_zero _

end BMSZ.Counting.JInduction
