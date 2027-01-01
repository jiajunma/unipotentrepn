import CombUnipotent.JInduction.JAssembleGlobal
import CombUnipotent.JInduction.JAssembleIntrinsic
import CombUnipotent.JInduction.JAssembleAmbient
import CombUnipotent.JInduction.JAssembleRecoverColumn
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Assembly and ambient action with the specified inclusion of the generated summand. -/
theorem generated_matrix_inclusion [Fintype G] [Fintype H] [Fintype C] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hA : A.IsIrreducible) (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) (q : Representation.IntertwiningMap (P.comp φ) A) (hq : q.toLinearMap.comp f.toLinearMap = LinearMap.id) (i : (generated φ A P f).toRepresentation.IntertwiningMap P) (hi : ∀ x, i x = x.val) : (∀ T : U →ₗ[ℂ] (generated φ A P f).toSubmodule, cosetAssemble φ (fun c => e (c,1)) (fun c => matrixLift A ((blockRestrict (generated φ A P f).toRepresentation (fun c => e (c,1)) (q.comp (restrictMap φ i)).toLinearMap ((finrank ℂ (generated φ A P f).toSubmodule : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T) c)) = matrixLift (generated φ A P f).toRepresentation (T.comp (q.comp (restrictMap φ i)).toLinearMap) ∧ (∀ g : G, (matrixLift (generated φ A P f).toRepresentation (T.comp (q.comp (restrictMap φ i)).toLinearMap)).coeff g = (((finrank ℂ (generated φ A P f).toSubmodule : ℂ) / (Fintype.card G : ℂ)) * LinearMap.trace ℂ U (((q.comp (restrictMap φ i)).toLinearMap.comp ((generated φ A P f).toRepresentation g⁻¹)).comp T))) ∧ (∀ v : V, P.asAlgebraHom (matrixLift (generated φ A P f).toRepresentation (T.comp (q.comp (restrictMap φ i)).toLinearMap)) v = (T (q v)).val) ∧ (∀ u : U, P.asAlgebraHom (matrixLift (generated φ A P f).toRepresentation (T.comp (q.comp (restrictMap φ i)).toLinearMap)) (f u) = (T u).val)) := by
  intro T
  obtain ⟨a, hpost⟩ :=
    (generated_post_index φ A P f (generated φ A P f) i hi).mp le_rfl
  have hS : ((generated φ A P f).toRepresentation).IsIrreducible :=
    generated_irreducible φ A P f hf hm
  have hu : 0 < finrank ℂ U := by
    apply Nat.pos_of_ne_zero
    intro hfin
    apply hf
    ext u
    rw [((finrank_zero_iff_forall_zero).mp hfin) u]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact assembled_matrix_lift φ e he (generated φ A P f).toRepresentation A
      (q.comp (restrictMap φ i)) T hu
  · intro g
    exact intrinsic_matrix_coefficient φ (generated φ A P f).toRepresentation A
      (q.comp (restrictMap φ i)) T g
  · intro v
    simpa only [hi] using
      (intrinsic_column_action φ A P hA f hf hm q hq
        (generated φ A P f).toRepresentation i a hpost e he hS T v)
  · intro u
    simpa only [hi] using
      (intrinsic_column_on_occurrence φ A P hA f hf hm q hq
        (generated φ A P f).toRepresentation i a hpost e he hS T u)

end BMSZ.Counting.JInduction
