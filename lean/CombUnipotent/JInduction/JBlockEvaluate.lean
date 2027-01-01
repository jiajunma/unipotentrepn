import CombUnipotent.JInduction.JBlockModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z X Y : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Evaluate the sum of translated maps on an input. -/
theorem blockEvaluate_apply [Fintype C] (S : Representation ℂ G Z) (d : C → G) (a : U →ₗ[ℂ] Z) (B : C → Module.End ℂ U) (x : U) :
    blockEvaluate S d a B x = ∑ c : C, S (d c) (a (B c x)) := by
  classical
  unfold blockEvaluate
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

end BMSZ.Counting.JInduction
