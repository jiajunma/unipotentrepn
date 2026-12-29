import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # A dependence relation gives a nonzero kernel vector
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module Polynomial
open scoped Classical

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]

theorem kernel_of_dependent {W : Type} [AddCommGroup W] [Module ℂ W] (v : I → V) (hv : LinearIndependent ℂ v) (f : V →ₗ[ℂ] W) (h : ¬ LinearIndependent ℂ (f ∘ v)) :
  ∃ x ∈ Submodule.span ℂ (Set.range v), x ≠ 0 ∧ f x = 0 := by
  by_contra hcon
  apply h
  apply hv.map (f := f)
  rw [Submodule.disjoint_def]
  intro x hx hxk
  by_contra hx0
  exact hcon ⟨x, hx, hx0, LinearMap.mem_ker.mp hxk⟩

end BMSZ.Counting.Continuation.AV.StringOperator
