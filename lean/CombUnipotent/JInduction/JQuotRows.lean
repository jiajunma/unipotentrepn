import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- The rows pull back to a reconstruction of the ambient retraction. -/
theorem supported_row_reconstruct [Fintype ι] (q : V →ₗ[ℂ] U) (l : ι → U →ₗ[ℂ] ℂ) (u : ι → U) (hu : ∀ y : U, y = ∑ j : ι, l j y • u j) (x : V) :
    q x = ∑ j : ι, ((l j).comp q) x • u j := by
  exact hu (q x)

end BMSZ.Counting.JInduction
