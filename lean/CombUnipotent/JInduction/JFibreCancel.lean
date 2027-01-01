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

/-- The quotient map is injective on projected representatives. -/
theorem supported_projected_classes (D : Submodule ℂ A) (M : A →ₗ[ℂ] A) (hm : ∀ a, M (M a) = M a) (L : (A ⧸ D) →ₗ[ℂ] A) (hl : ∀ a, L (D.mkQ a) = M a) (a b : A) :
    D.mkQ (M a) = D.mkQ (M b) ↔ M a = M b := by
  constructor
  · intro h
    simpa only [hl, hm] using congrArg L h
  · intro h
    exact congrArg (fun x : A => D.mkQ x) h

end BMSZ.Counting.JInduction
