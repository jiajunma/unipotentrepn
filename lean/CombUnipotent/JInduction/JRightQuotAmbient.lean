import CombUnipotent.JInduction.Passage
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JRightQuotInto
import CombUnipotent.JInduction.JRightQuotNonzero
import CombUnipotent.JInduction.JRightQuotInclude

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y Z : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- A nonzero quotient constituent has a nonzero ambient representative in the given span. -/
theorem cell_quotient_ambient [Finite G] (A : Representation ℂ G X) (V : Subrepresentation A) (N : Subrepresentation V.toRepresentation) (C : Representation ℂ G Z) (i : C.IntertwiningMap N.quotient) (hi : i ≠ 0) : ∃ f : C.IntertwiningMap A, f ≠ 0 ∧ ∀ z, f z ∈ V.toSubmodule := by
  obtain ⟨j, hj⟩ := cell_quotient_into V.toRepresentation N C i
  obtain ⟨f, hf, hs⟩ := cell_quotient_include A V C j
    (cell_quotient_nonzero V.toRepresentation N C i hi j hj)
  refine ⟨f, hf, ?_⟩
  intro z
  rw [hs z]
  exact (j z).property

end BMSZ.Counting.JInduction
