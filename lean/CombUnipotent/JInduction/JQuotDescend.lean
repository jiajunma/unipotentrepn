import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- Linear restriction descends through a subspace of the kernel. -/
theorem supported_linear_descent (d : A →ₗ[ℂ] B) (D : Submodule ℂ A) (hD : D ≤ LinearMap.ker d) :
    ∃ a : (A ⧸ D) →ₗ[ℂ] B, ∀ w, a (D.mkQ w) = d w := by
  refine ⟨D.liftQ d hD, ?_⟩
  intro w
  rfl

end BMSZ.Counting.JInduction
