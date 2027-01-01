import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- Changing the subgroup coordinates is invertible. -/
theorem block_switch_inverse (A : Representation ℂ H U) (w : C → H) (B : C → Module.End ℂ U) : (fun c => (A (w c)).comp ((A (w c)⁻¹).comp (B c))) = B := by
  funext c
  apply LinearMap.ext
  intro v
  change ((A (w c)).comp (A ((w c)⁻¹))) (B c v) = B c v
  have hcomp : (A (w c)).comp (A ((w c)⁻¹)) = 1 := by
    change A (w c) * A ((w c)⁻¹) = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  exact congrArg (fun f : Module.End ℂ U => f (B c v)) hcomp

end BMSZ.Counting.JInduction
