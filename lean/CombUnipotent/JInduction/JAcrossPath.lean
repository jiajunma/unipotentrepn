import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Relation
open scoped Classical MonoidAlgebra
variable {H G V I : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V]

/-- Edge equalities imply equality on an internal path. -/
theorem integral_path_equal (E : I → I → Prop) {U : Type} (S : I → U) (he : ∀ j k, E j k → S j = S k) (j k : I) (h : ReflTransGen E j k) : S j = S k := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (he _ _ hbc)

end BMSZ.Counting.JInduction
