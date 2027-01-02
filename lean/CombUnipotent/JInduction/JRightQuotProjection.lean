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

/-- The actual quotient map is a surjective intertwiner. -/
theorem cell_quotient_projection (A : Representation ℂ G X) (N : Subrepresentation A) :
    ∃ p : A.IntertwiningMap N.quotient, (∀ x, p x = N.toSubmodule.mkQ x) ∧ Function.Surjective p := by
  let p : A.IntertwiningMap N.quotient :=
    { toLinearMap := N.toSubmodule.mkQ
      isIntertwining' := fun g => rfl }
  refine ⟨p, ?_, ?_⟩
  · intro x
    rfl
  · exact N.toSubmodule.mkQ_surjective

end BMSZ.Counting.JInduction
