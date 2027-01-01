import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Projection back to the chosen range is idempotent. -/
theorem block_split_idempotent (F : X →ₗ[ℂ] Y) (J : Y →ₗ[ℂ] X) (h : ∀ y, F (J y) = y) : (J.comp F).comp (J.comp F) = J.comp F := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  rw [h (F x)]

end BMSZ.Counting.JInduction
