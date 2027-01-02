import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JQuotDescend

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y Z : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- An equivariant linear map killing a subrepresentation descends with its values on classes. -/
theorem right_row_descend (A : Representation ℂ G Y) (N : Subrepresentation A) (S : Representation ℂ G X) (L : Y →ₗ[ℂ] X) (hL : ∀ g y, L (A g y) = S g (L y)) (hN : N.toSubmodule ≤ LinearMap.ker L) : ∃ q : N.quotient.IntertwiningMap S, ∀ y, q (N.toSubmodule.mkQ y) = L y := by
  obtain ⟨f, hf⟩ := supported_linear_descent L N.toSubmodule hN
  let q : N.quotient.IntertwiningMap S :=
    { toLinearMap := f
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro x
        obtain ⟨y, rfl⟩ := N.toSubmodule.mkQ_surjective x
        change f (N.toSubmodule.mkQ (A g y)) = S g (f (N.toSubmodule.mkQ y))
        rw [hf, hf]
        exact hL g y }
  refine ⟨q, ?_⟩
  intro y
  exact hf y

end BMSZ.Counting.JInduction
