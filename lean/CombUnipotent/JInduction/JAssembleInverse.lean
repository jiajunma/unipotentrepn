import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The subgroup inverse and the representative inverse. -/
theorem coset_inverse_action (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (c : C) (h : H) : S (e (c,h))⁻¹ = (S (φ h⁻¹)).comp (S (e (c,1))⁻¹) := by
  rw [he c h, mul_inv_rev, ← map_inv φ, map_mul S, Module.End.mul_eq_comp]

end BMSZ.Counting.JInduction
