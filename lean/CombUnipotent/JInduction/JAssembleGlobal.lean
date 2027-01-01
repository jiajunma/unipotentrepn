import CombUnipotent.JInduction.JAssembleExpand
import CombUnipotent.JInduction.JAssembleMatch
import CombUnipotent.JInduction.JAssembleReindex
import CombUnipotent.JInduction.JAssembleRecover
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The section assembled from subgroup matrices equals the intrinsic group algebra element. -/
theorem assembled_matrix_lift [Fintype G] [Fintype H] [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (A : Representation ℂ H U) (b : Representation.IntertwiningMap (S.comp φ) A) (T : U →ₗ[ℂ] Z) (hu : 0 < finrank ℂ U) : cosetAssemble φ (fun c => e (c,1)) (fun c => matrixLift A ((blockRestrict S (fun c => e (c,1)) b.toLinearMap ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T) c)) = matrixLift S (T.comp b.toLinearMap) := by
  rw [cosetAssemble_expand φ e he A
    (blockRestrict S (fun c => e (c, 1)) b.toLinearMap
      ((finrank ℂ Z : ℂ) /
        ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T)]
  simp_rw [coset_match_coefficient φ e he S A b T hu]
  rw [coset_group_sum e
    (fun g => (matrixLift S (T.comp b.toLinearMap)).coeff g •
      MonoidAlgebra.single g (1 : ℂ))]
  exact matrix_lift_recover S (T.comp b.toLinearMap)

end BMSZ.Counting.JInduction
