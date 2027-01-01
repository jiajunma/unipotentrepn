import CombUnipotent.CountingProof.WeylFibre
import CombUnipotent.JInduction.JMatrixResidual

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- A map killing the complement is its own extension after restriction. -/
theorem matrix_kernel_factor (q : V →ₗ[ℂ] U) (f : U →ₗ[ℂ] V) (hf : q.comp f = LinearMap.id) (L : V →ₗ[ℂ] Z) (h : LinearMap.ker q ≤ LinearMap.ker L) : (L.comp f).comp q = L := by
  apply LinearMap.ext
  intro x
  change L (f (q x)) = L x
  have hx := h (matrix_projector_residual q f hf x)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hx
  exact hx.symm

end BMSZ.Counting.JInduction
