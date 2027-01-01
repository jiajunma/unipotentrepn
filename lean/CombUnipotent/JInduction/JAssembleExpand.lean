import CombUnipotent.JInduction.JAssemblePoint
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Expand the assembled family in group basis elements. -/
theorem cosetAssemble_expand [Fintype H] [Fintype C] [FiniteDimensional ℂ U] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (A : Representation ℂ H U) (B : C → Module.End ℂ U) : cosetAssemble φ (fun c => e (c,1)) (fun c => matrixLift A (B c)) = ∑ c : C, ∑ h : H, (((finrank ℂ U : ℂ) / (Fintype.card H : ℂ)) * LinearMap.trace ℂ U ((A h⁻¹).comp (B c))) • (MonoidAlgebra.single (e (c,h)) (1 : ℂ)) := by
  classical
  simp only [cosetAssemble, matrixLift, map_smul, map_sum, mul_smul_comm,
    Finset.mul_sum, Finset.smul_sum, smul_smul]
  simp only [coset_push_translate φ e he]

end BMSZ.Counting.JInduction
