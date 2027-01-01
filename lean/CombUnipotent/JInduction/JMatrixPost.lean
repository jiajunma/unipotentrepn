import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- An equivariant map passes through the rectangular sum. -/
theorem rectangularSum_post [Fintype H] (S : Representation ℂ H U) (P : Representation ℂ H V) (q : P.IntertwiningMap S) (B : U →ₗ[ℂ] V) : q.toLinearMap.comp (rectangularSum S P B) = rectangularSum S S (q.toLinearMap.comp B) := by
  ext u
  simp only [rectangularSum, LinearMap.comp_apply, LinearMap.sum_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro h _
  simp only [Representation.linHom_apply, LinearMap.comp_apply]
  exact Representation.IntertwiningMap.isIntertwining P S q h (B ((S h⁻¹) u))

end BMSZ.Counting.JInduction
