import CombUnipotent.JInduction.JAssembleGlobal
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Independence of the representatives and even the index type. -/
theorem assembled_matrix_change [Fintype G] [Fintype H] [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (A : Representation ℂ H U) (b : Representation.IntertwiningMap (S.comp φ) A) (T : U →ₗ[ℂ] Z) (hu : 0 < finrank ℂ U) [Fintype C'] (e' : C' × H ≃ G) (he' : ∀ c h, e' (c,h) = e' (c,1) * φ h) : cosetAssemble φ (fun c => e (c,1)) (fun c => matrixLift A ((blockRestrict S (fun c => e (c,1)) b.toLinearMap ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T) c)) = cosetAssemble φ (fun c => e' (c,1)) (fun c => matrixLift A ((blockRestrict S (fun c => e' (c,1)) b.toLinearMap ((finrank ℂ Z : ℂ) / ((Fintype.card C' : ℂ) * (finrank ℂ U : ℂ))) T) c)) := by
  exact (assembled_matrix_lift φ e he S A b T hu).trans
    (assembled_matrix_lift φ e' he' S A b T hu).symm

end BMSZ.Counting.JInduction
