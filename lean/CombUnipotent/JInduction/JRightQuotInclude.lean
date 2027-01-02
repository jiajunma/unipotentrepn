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

/-- Inclusion carries each nonzero map into the ambient representation with the same values. -/
theorem cell_quotient_include (A : Representation ℂ G X) (V : Subrepresentation A) (C : Representation ℂ G Z) (j : C.IntertwiningMap V.toRepresentation) (hj : j ≠ 0) : ∃ f : C.IntertwiningMap A, f ≠ 0 ∧ ∀ z, f z = (j z).val := by
  let k : V.toRepresentation.IntertwiningMap A :=
    { toLinearMap := V.toSubmodule.subtype
      isIntertwining' := fun g => rfl }
  refine ⟨k.comp j, ?_, ?_⟩
  · intro h
    apply hj
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    have hz := congrArg (fun f : C.IntertwiningMap A => f z) h
    exact hz
  · intro z
    rfl

end BMSZ.Counting.JInduction
