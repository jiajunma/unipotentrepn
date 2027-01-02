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

/-- The image of a map to a restricted type is stable at full subgroup. -/
theorem right_row_range (H : Subgroup G) (hH : H = ⊤) (S : Representation ℂ G X) (B : Representation ℂ H Y) (q : B.IntertwiningMap (S.comp H.subtype)) : ∀ g : G, ∀ x ∈ LinearMap.range q.toLinearMap, S g x ∈ LinearMap.range q.toLinearMap := by
  intro g x hx
  obtain ⟨y, hy⟩ := hx
  subst x
  have hg : g ∈ H := by
    rw [hH]
    exact Subgroup.mem_top g
  refine ⟨B ⟨g, hg⟩ y, ?_⟩
  simpa using
    (IntertwiningMap.isIntertwining B (S.comp H.subtype) q ⟨g, hg⟩ y)

end BMSZ.Counting.JInduction
