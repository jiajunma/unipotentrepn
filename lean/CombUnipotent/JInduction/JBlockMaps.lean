import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- The split maps are onto and one to one. -/
theorem block_split_maps (F : X →ₗ[ℂ] Y) (J : Y →ₗ[ℂ] X) (h : ∀ y, F (J y) = y) :
    Function.Surjective F ∧ Function.Injective J := by
  refine ⟨?_, ?_⟩
  · intro y
    exact ⟨J y, h y⟩
  · intro y z hyz
    calc
      y = F (J y) := (h y).symm
      _ = F (J z) := congrArg F hyz
      _ = z := h z

end BMSZ.Counting.JInduction
