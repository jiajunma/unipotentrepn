import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Scalar multiples of one lie in the span -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {A : Type} [Ring A] [Algebra ℂ A] (P : Set A)

/-- Scalar multiples of one lie in the span. -/
theorem window_algebra_one (h : (1 : A) ∈ P) : ∀ z : ℂ, algebraMap ℂ A z ∈ Submodule.span ℂ P := by
  intro z
  rw [Algebra.algebraMap_eq_smul_one]
  exact (Submodule.span ℂ P).smul_mem z (Submodule.subset_span h)

end BMSZ.Theory.LeviExtension.CompactBase
