import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y Z : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- An equivalence with the dual carries a nonzero restricted map back to the original type. -/
theorem right_row_original (H : Subgroup G) (S : Representation ℂ G X) (B : Representation ℂ H Y) (p : Representation.Equiv S.dual S) (j : Representation.IntertwiningMap (S.dual.comp H.subtype) B) (hj : j ≠ 0) : ∃ i : Representation.IntertwiningMap (S.comp H.subtype) B, i ≠ 0 := by
  let r : Representation.IntertwiningMap (S.comp H.subtype) (S.dual.comp H.subtype) :=
    { toLinearMap := p.symm.toLinearMap
      isIntertwining' := fun g => p.symm.toIntertwiningMap.isIntertwining' g.val }
  refine ⟨j.comp r, ?_⟩
  intro h
  apply hj
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change j x = 0
  have h' := congrArg (fun t : Representation.IntertwiningMap (S.comp H.subtype) B => t (p x)) h
  change j (p.symm (p x)) = 0 at h'
  simpa only [p.symm_apply_apply] using h'

end BMSZ.Counting.JInduction
