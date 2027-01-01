import CombUnipotent.JInduction.JBlockDisjoint
import CombUnipotent.JInduction.JBlockFull
import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- A linear section gives complementary subspaces. -/
theorem block_split_complement (F : X →ₗ[ℂ] Y) (J : Y →ₗ[ℂ] X) (h : ∀ y, F (J y) = y) : IsCompl (LinearMap.range J) (LinearMap.ker F) := by
  refine ⟨block_split_disjoint F J h, ?_⟩
  rw [codisjoint_iff]
  exact block_split_sup F J h

end BMSZ.Counting.JInduction
