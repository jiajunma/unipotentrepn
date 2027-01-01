import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- A right inverse gives both surjectivity and injectivity of the section. -/
theorem supported_linear_surjective (d : A →ₗ[ℂ] B) (s : B →ₗ[ℂ] A) (hs : ∀ y, d (s y) = y) : Function.Surjective d ∧ Function.Injective s := by
  constructor
  · exact fun y => ⟨s y, hs y⟩
  · intro x₁ x₂ h
    have h' := congrArg (fun a => d a) h
    rw [hs, hs] at h'
    exact h'

end BMSZ.Counting.JInduction
