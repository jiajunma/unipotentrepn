import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # A kernel vector forces dependence of the images
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module Polynomial
open scoped Classical

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]

theorem dependent_of_kernel {W : Type} [AddCommGroup W] [Module ℂ W] (v : I → V) (f : V →ₗ[ℂ] W) (x : V) (hx : x ∈ Submodule.span ℂ (Set.range v)) (hn : x ≠ 0) (hz : f x = 0) :
  ¬ LinearIndependent ℂ (f ∘ v) := by
  intro h
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  simp only [map_sum, map_smul] at hz
  have hc : ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp h c hz
  exact hn (by simp [hc])

end BMSZ.Counting.Continuation.AV.StringOperator
