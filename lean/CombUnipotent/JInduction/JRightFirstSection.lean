import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JRightQuotLift
import CombUnipotent.JInduction.JRightFirstOnto

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y Z : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- Splitting a nonzero row over the finite full subgroup produces a nonzero section. -/
theorem right_row_section [Finite G] (H : Subgroup G) (hH : H = ⊤) (S : Representation ℂ G X) (hs : S.IsIrreducible) (B : Representation ℂ H Y) (q : B.IntertwiningMap (S.comp H.subtype)) (hn : q ≠ 0) : ∃ j : Representation.IntertwiningMap (S.comp H.subtype) B, j ≠ 0 ∧ ∀ x, q (j x) = x := by
  haveI : Finite H := Finite.of_injective (fun x : H => (x : G)) (fun a b h => Subtype.ext h)
  obtain ⟨j, hj⟩ := cell_quotient_lift B (S.comp H.subtype) (S.comp H.subtype) q
    (right_row_onto H hH S hs B q hn) (IntertwiningMap.id _)
  refine ⟨j, ?_, hj⟩
  intro hj0
  apply hn
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  change q y = 0
  have h : q (j (q y)) = q y := hj (q y)
  rw [hj0] at h
  simpa using h.symm

end BMSZ.Counting.JInduction
