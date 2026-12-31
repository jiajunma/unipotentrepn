import CombUnipotent.LeviExtension.WindowAlgebraAction
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # The span of P is closed under multiplication -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {A : Type} [Ring A] [Algebra ℂ A] (P : Set A)

/-- The span of P is closed under multiplication. -/
theorem window_algebra_multiply (hm : ∀ a b : A, a ∈ P → b ∈ P → a * b ∈ P) : ∀ a ∈ Submodule.span ℂ P, ∀ b ∈ Submodule.span ℂ P, a * b ∈ Submodule.span ℂ P := by
  intro a ha b hb
  refine Submodule.span_induction (motive := fun x _ ↦ x * b ∈ Submodule.span ℂ P) ?_ ?_ ?_ ?_ ha
  · intro x hx
    exact window_algebra_action (P := P) hm x hx b hb
  · rw [zero_mul]
    exact Submodule.zero_mem _
  · intro x y hx hy ihx ihy
    rw [add_mul]
    exact Submodule.add_mem _ ihx ihy
  · intro r x hx ih
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r ih

end BMSZ.Theory.LeviExtension.CompactBase
