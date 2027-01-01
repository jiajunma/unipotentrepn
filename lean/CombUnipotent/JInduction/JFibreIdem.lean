import CombUnipotent.Annihilator.Powers
import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z A E : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup E] [Module ℂ E]

/-- The descended projection is idempotent on the entire quotient. -/
theorem supported_projection_idempotent (D : Submodule ℂ A) (M : A →ₗ[ℂ] A) (hm : ∀ a, M (M a) = M a) (Q : (A ⧸ D) →ₗ[ℂ] (A ⧸ D)) (hq : ∀ a, Q (D.mkQ a) = D.mkQ (M a)) (x : A ⧸ D) : Q (Q x) = Q x := by
  obtain ⟨a, rfl⟩ := D.mkQ_surjective x
  calc
    Q (Q (D.mkQ a)) = Q (D.mkQ (M a)) := by rw [hq a]
    _ = D.mkQ (M (M a)) := hq (M a)
    _ = D.mkQ (M a) := by rw [hm a]
    _ = Q (D.mkQ a) := (hq a).symm

end BMSZ.Counting.JInduction
