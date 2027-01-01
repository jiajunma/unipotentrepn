import CombUnipotent.JInduction.JRowNormalized
import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- A nonzero output is detected by a column with values in the source. -/
theorem column_map_separates (b : Z →ₗ[ℂ] U) (z : Z) (hn : b z ≠ 0) : ∃ T : U →ₗ[ℂ] Z, T (b z) ≠ 0 := by
  have hz : z ≠ 0 := by
    intro hz
    apply hn
    rw [hz, map_zero]
  obtain ⟨l, hl⟩ := dual_row_normalization (b z) hn
  refine ⟨l.smulRight z, ?_⟩
  change l (b z) • z ≠ 0
  rw [hl, one_smul]
  exact hz

end BMSZ.Counting.JInduction
