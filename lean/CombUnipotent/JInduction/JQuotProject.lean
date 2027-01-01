import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- Projection preserves an explicit right inverse on the quotient. -/
theorem supported_linear_section (d : A →ₗ[ℂ] B) (s : B →ₗ[ℂ] A) (hs : ∀ y, d (s y) = y) (D : Submodule ℂ A) (a : (A ⧸ D) →ₗ[ℂ] B) (ha : ∀ w, a (D.mkQ w) = d w) : ∃ b : B →ₗ[ℂ] (A ⧸ D), (∀ y, b y = D.mkQ (s y)) ∧ (∀ y, a (b y) = y) := by
  refine ⟨D.mkQ.comp s, ?_, ?_⟩
  · intro y
    rfl
  · intro y
    change a (D.mkQ (s y)) = y
    rw [ha, hs]

end BMSZ.Counting.JInduction
