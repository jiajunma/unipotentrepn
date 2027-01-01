import CombUnipotent.JInduction.JAssembleIntertwine
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The translated section entry as a scaled operator. -/
theorem coset_restricted_term [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (A : Representation ℂ H U) (b : Representation.IntertwiningMap (S.comp φ) A) (T : U →ₗ[ℂ] Z) (c : C) (h : H) : (A h⁻¹).comp ((blockRestrict S (fun c => e (c,1)) b.toLinearMap ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T) c) = ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) • ((b.toLinearMap.comp (S (e (c,h))⁻¹)).comp T) := by
  change (A h⁻¹).comp
      (((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) •
        ((b.toLinearMap.comp (S (e (c,1))⁻¹)).comp T)) = _
  rw [LinearMap.comp_smul, coset_retracted_action φ e he S A b T c h]

end BMSZ.Counting.JInduction
