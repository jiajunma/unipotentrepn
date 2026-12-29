import CombUnipotent.Theory.JAMSExtendLie
import CombUnipotent.Theory.JAMSLinearColumns
import CombUnipotent.Theory.JAMSExponential

/-! # Invertible generator transport and the linear model in any basis -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

theorem extendLie_comp {L M : Type} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M] (e :
    L ≃ₗ⁅ℂ⁆ M) :
    (extendLie e.symm).comp (extendLie e) = AlgHom.id ℂ (UniversalEnvelopingAlgebra ℂ L) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  refine LieHom.ext fun x ↦ ?_
  change extendLie e.symm (extendLie e (ι ℂ x)) = ι ℂ x
  have h : extendLie e (ι ℂ x) = ι ℂ (e x) := by
    unfold extendLie
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  rw [h]
  unfold extendLie
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  change ι ℂ (e.symm (e x)) = ι ℂ x
  rw [e.symm_apply_apply]

theorem end_surjective {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V) :
    Function.Surjective (asEnd B) := by
  intro T
  refine ⟨(⟨(Matrix.toLinAlgEquiv B).symm T,
    linear_full_matrix ((Matrix.toLinAlgEquiv B).symm T)⟩ : Family.linear.Lie n), ?_⟩
  exact (Matrix.toLinAlgEquiv B).apply_symm_apply T

end BMSZ.Theory.Paper.JAMS.Family
