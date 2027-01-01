import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Trace of a translated rank-one matrix. -/
theorem matrix_lift_rank_trace [FiniteDimensional ℂ U] (B : Module.End ℂ U) (φ : U →ₗ[ℂ] ℂ) (u : U) :
    LinearMap.trace ℂ U (B.comp (φ.smulRight u)) = φ (B u) := by
  have h : B.comp (φ.smulRight u) = φ.smulRight (B u) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul]
  rw [h]
  exact LinearMap.trace_smulRight φ (B u)

end BMSZ.Counting.JInduction
