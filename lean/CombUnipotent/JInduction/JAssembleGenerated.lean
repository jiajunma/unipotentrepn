import CombUnipotent.JInduction.JAssembleSpan
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The group algebra lift of any column on the actual generated summand. -/
theorem generated_matrix_lift [Fintype G] [Fintype H] [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hA : A.IsIrreducible) (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) : ∃ q : Representation.IntertwiningMap (P.comp φ) A, ∃ i : (generated φ A P f).toRepresentation.IntertwiningMap P, q.toLinearMap.comp f.toLinearMap = LinearMap.id ∧ (∀ x, i x = x.val) ∧ (∀ T : U →ₗ[ℂ] (generated φ A P f).toSubmodule, cosetAssemble φ (fun c => e (c,1)) (fun c => matrixLift A ((blockRestrict (generated φ A P f).toRepresentation (fun c => e (c,1)) (q.comp (restrictMap φ i)).toLinearMap ((finrank ℂ (generated φ A P f).toSubmodule : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T) c)) = matrixLift (generated φ A P f).toRepresentation (T.comp (q.comp (restrictMap φ i)).toLinearMap) ∧ (∀ g : G, (matrixLift (generated φ A P f).toRepresentation (T.comp (q.comp (restrictMap φ i)).toLinearMap)).coeff g = (((finrank ℂ (generated φ A P f).toSubmodule : ℂ) / (Fintype.card G : ℂ)) * LinearMap.trace ℂ U (((q.comp (restrictMap φ i)).toLinearMap.comp ((generated φ A P f).toRepresentation g⁻¹)).comp T))) ∧ (∀ v : V, P.asAlgebraHom (matrixLift (generated φ A P f).toRepresentation (T.comp (q.comp (restrictMap φ i)).toLinearMap)) v = (T (q v)).val) ∧ (∀ u : U, P.asAlgebraHom (matrixLift (generated φ A P f).toRepresentation (T.comp (q.comp (restrictMap φ i)).toLinearMap)) (f u) = (T u).val)) := by
  obtain ⟨q, hq⟩ := restriction_retraction_exists φ A P f hf hA
  obtain ⟨i, hi⟩ := generated_inclusion_exists P (generated φ A P f)
  exact ⟨q, i, hq, hi, generated_matrix_inclusion φ e he A P f hf hA hm q hq i hi⟩

end BMSZ.Counting.JInduction
