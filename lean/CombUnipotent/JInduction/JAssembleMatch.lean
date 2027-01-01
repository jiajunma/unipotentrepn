import CombUnipotent.JInduction.JAssembleNormalize
import CombUnipotent.JInduction.JAssembleIntrinsic
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Match each term to the intrinsic coefficient. -/
theorem coset_match_coefficient [Fintype G] [Fintype H] [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (A : Representation ℂ H U) (b : Representation.IntertwiningMap (S.comp φ) A) (T : U →ₗ[ℂ] Z) (hu : 0 < finrank ℂ U) (c : C) (h : H) : (((finrank ℂ U : ℂ) / (Fintype.card H : ℂ)) * LinearMap.trace ℂ U ((A h⁻¹).comp ((blockRestrict S (fun c => e (c,1)) b.toLinearMap ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T) c))) = (matrixLift S (T.comp b.toLinearMap)).coeff (e (c,h)) := by
  exact (coset_assembled_coefficient φ e he S A b T hu c h).trans
    (intrinsic_matrix_coefficient φ S A b T (e (c, h))).symm

end BMSZ.Counting.JInduction
