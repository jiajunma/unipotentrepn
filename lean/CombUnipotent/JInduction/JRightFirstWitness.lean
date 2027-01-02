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

/-- A nonzero operator family has a coefficient detected by a single functional. -/
theorem right_row_witness (M : Y →ₗ[ℂ] Module.End ℂ X) (hn : ∃ y, M y ≠ 0) :
    ∃ (f : Dual ℂ X) (y : Y) (x : X), f (M y x) ≠ 0 := by
  obtain ⟨y, hy⟩ := hn
  by_contra h
  apply hy
  apply LinearMap.ext
  intro x
  change M y x = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  by_contra hf
  exact h ⟨f, y, x, hf⟩

end BMSZ.Counting.JInduction
