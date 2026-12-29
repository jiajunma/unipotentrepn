import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Basic.Complex.Basic

/-! # The range of an intertwiner is invariant
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

variable {A V W : Type} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (d : A →ₐ[ℂ] End ℂ V) (e : A →ₐ[ℂ] End ℂ W)
    (f : V →ₗ[ℂ] W) (hf : ∀ a x, f (d a x) = e a (f x))

include hf in
theorem range_stable (a : A) (w : W) (hw : w ∈ LinearMap.range f) :
  e a w ∈ LinearMap.range f := by
  rcases hw with ⟨v, rfl⟩
  exact ⟨d a v, hf a v⟩

end BMSZ.Counting.Continuation.AV.StringOperator
