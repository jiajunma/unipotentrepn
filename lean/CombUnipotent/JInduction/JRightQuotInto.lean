import CombUnipotent.JInduction.Passage
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JRightQuotProjection
import CombUnipotent.JInduction.JRightQuotLift

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y Z : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- Lift an intertwiner from an arbitrary representation to representatives of its quotient values. -/
theorem cell_quotient_into [Finite G] (A : Representation ℂ G X) (N : Subrepresentation A)
    (C : Representation ℂ G Z) (i : C.IntertwiningMap N.quotient) :
    ∃ j : C.IntertwiningMap A, ∀ z, N.toSubmodule.mkQ (j z) = i z := by
  obtain ⟨p, hp, hs⟩ := cell_quotient_projection A N
  obtain ⟨j, hj⟩ := cell_quotient_lift A N.quotient C p hs i
  refine ⟨j, fun z => ?_⟩
  rw [← hp (j z)]
  exact hj z

end BMSZ.Counting.JInduction
