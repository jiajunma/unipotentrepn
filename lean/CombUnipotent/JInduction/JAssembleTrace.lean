import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Cyclicity for the retracted column. -/
theorem coset_rectangular_trace [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z] (φ : H →* G) (S : Representation ℂ G Z) (A : Representation ℂ H U) (b : Representation.IntertwiningMap (S.comp φ) A) (T : U →ₗ[ℂ] Z) (g : G) : LinearMap.trace ℂ U ((b.toLinearMap.comp (S g⁻¹)).comp T) = LinearMap.trace ℂ Z ((S g⁻¹).comp (T.comp b.toLinearMap)) := by
  have h := LinearMap.trace_comp_comm' ((S g⁻¹).comp T) b.toLinearMap
  first
  | simpa only [LinearMap.comp_assoc] using h.symm
  | simpa only [LinearMap.comp_assoc] using h

end BMSZ.Counting.JInduction
