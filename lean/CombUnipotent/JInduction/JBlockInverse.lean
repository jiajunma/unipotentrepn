import CombUnipotent.JInduction.JBlockCard
import CombUnipotent.JInduction.JBlockTarget
import CombUnipotent.JInduction.JBlockCancel
import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- On split inclusions the numerical factors are reciprocal. -/
theorem block_normalization [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z] (e : C × H ≃ G) (a : U →ₗ[ℂ] Z) (q : Z →ₗ[ℂ] U) (ha : q.comp a = LinearMap.id) (hu : 0 < finrank ℂ U) : ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) * ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ) / (finrank ℂ Z : ℂ)) = 1 := by
  refine block_scalar_cancel _ _ _ (block_card_ne_zero e) ?_ ?_
  · exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu)
  · exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (block_target_dimension a q ha hu).2)

end BMSZ.Counting.JInduction
