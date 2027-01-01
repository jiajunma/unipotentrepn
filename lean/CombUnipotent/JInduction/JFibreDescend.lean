import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JQuotDescend
import CombUnipotent.JInduction.JFibreIdem
import CombUnipotent.JInduction.JFibreRemainder
import CombUnipotent.JInduction.JFibreCancel
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z A E : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup E] [Module ℂ E]

/-- The full kernel and projected injectivity are compatible with one endomorphism. -/
theorem supported_projection_descends (D : Submodule ℂ A) (M : A →ₗ[ℂ] A) (hm : ∀ a, M (M a) = M a) (hk : D ≤ LinearMap.ker M)  : ∃ Q : (A ⧸ D) →ₗ[ℂ] (A ⧸ D), (∀ a, Q (D.mkQ a) = D.mkQ (M a)) ∧ (∀ x, Q (Q x) = Q x) ∧ (∀ a b, D.mkQ (M a) = D.mkQ (M b) ↔ M a = M b) ∧ (LinearMap.ker Q : Set (A ⧸ D)) = Set.range (fun a => D.mkQ (a - M a)) := by
  obtain ⟨L, hl⟩ := supported_linear_descent M D hk
  have hq : ∀ a, (D.mkQ.comp L) (D.mkQ a) = D.mkQ (M a) := by
    intro a
    simp only [LinearMap.comp_apply, hl]
  refine ⟨D.mkQ.comp L, hq, ?_, ?_, ?_⟩
  · intro x
    exact supported_projection_idempotent D M hm (D.mkQ.comp L) hq x
  · intro a b
    exact supported_projected_classes D M hm L hl a b
  · exact supported_projection_kernel D M hm (D.mkQ.comp L) hq

end BMSZ.Counting.JInduction
