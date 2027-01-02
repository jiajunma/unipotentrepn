import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JRightFirstWitness
import CombUnipotent.JInduction.JRightFirstMap
import CombUnipotent.JInduction.JRightFirstDescend

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y Z : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- A nonzero operator family gives a nonzero map from the quotient into the dual. -/
theorem right_row_nonzero (A : Representation ℂ G Y) (N : Subrepresentation A) (S : Representation ℂ G X) (M : Y →ₗ[ℂ] Module.End ℂ X) (hm : ∀ g y x, M (A g y) x = M y (S g⁻¹ x)) (hz : ∀ y ∈ N.toSubmodule, M y = 0) (hn : ∃ y, M y ≠ 0) : ∃ q : N.quotient.IntertwiningMap S.dual, q ≠ 0 := by
  obtain ⟨f, y, x, h⟩ := right_row_witness M hn
  obtain ⟨L, hl, he, hN⟩ := right_row_map A N S M hm hz f
  obtain ⟨q, hq⟩ := right_row_descend A N S.dual L he hN
  refine ⟨q, ?_⟩
  intro hq0
  rw [hq0] at hq
  apply h
  rw [← hl y x, ← hq y]
  simp

end BMSZ.Counting.JInduction
