import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Group.Subgroup.Lattice

/-! # Membership in the zero generalized eigenspace
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

theorem zero_power_mem {V : Type*} [AddCommGroup V] [Module ℂ V] (E : End ℂ V) (v : V) (k : ℕ) (h : (E^k) v = 0) :
  v ∈ E.maxGenEigenspace 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  simp only [zero_smul, sub_zero]
  exact ⟨k, h⟩

end BMSZ.Counting.Continuation.AV.StringOperator
