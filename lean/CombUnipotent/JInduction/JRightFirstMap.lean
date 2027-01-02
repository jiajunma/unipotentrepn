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

/-- A row is equivariant and kills the strict space. -/
theorem right_row_map (A : Representation ℂ G Y) (N : Subrepresentation A) (S : Representation ℂ G X) (M : Y →ₗ[ℂ] Module.End ℂ X) (hm : ∀ g y x, M (A g y) x = M y (S g⁻¹ x)) (hz : ∀ y ∈ N.toSubmodule, M y = 0) (f : Dual ℂ X) : ∃ L : Y →ₗ[ℂ] Dual ℂ X, (∀ y x, L y x = f (M y x)) ∧ (∀ g y, L (A g y) = S.dual g (L y)) ∧ N.toSubmodule ≤ LinearMap.ker L := by
  let L : Y →ₗ[ℂ] Dual ℂ X := (LinearMap.llcomp ℂ X X ℂ f).comp M
  refine ⟨L, ?_, ?_, ?_⟩
  · intro y x
    rfl
  · intro g y
    apply LinearMap.ext
    intro x
    change f (M (A g y) x) = f (M y (S g⁻¹ x))
    rw [hm g y x]
  · intro y hy
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    change f (M y x) = 0
    rw [hz y hy, LinearMap.zero_apply, map_zero]

end BMSZ.Counting.JInduction
