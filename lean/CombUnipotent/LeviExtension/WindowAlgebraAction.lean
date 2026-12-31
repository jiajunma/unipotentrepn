import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Left multiplication by a preserves the span of P -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {A : Type} [Ring A] [Algebra ℂ A] (P : Set A)

/-- Left multiplication by a preserves the span of P. -/
theorem window_algebra_action (hm : ∀ a b : A, a ∈ P → b ∈ P → a * b ∈ P) (a : A) (ha : a ∈ P) : ∀ b ∈ Submodule.span ℂ P, a * b ∈ Submodule.span ℂ P := by
  intro b hb
  refine Submodule.span_induction (motive := fun x _ ↦ a * x ∈ Submodule.span ℂ P) ?_ ?_ ?_ ?_ hb
  · intro x hx
    exact Submodule.subset_span (hm a x ha hx)
  · rw [mul_zero]
    exact (Submodule.span ℂ P).zero_mem
  · intro x y hx hy hix hiy
    rw [mul_add]
    exact (Submodule.span ℂ P).add_mem hix hiy
  · intro r x hx hix
    rw [mul_smul_comm]
    exact (Submodule.span ℂ P).smul_mem r hix

end BMSZ.Theory.LeviExtension.CompactBase
