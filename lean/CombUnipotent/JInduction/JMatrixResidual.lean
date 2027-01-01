import CombUnipotent.CountingProof.WeylFibre

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The residual after projection to a section lies in the kernel. -/
theorem matrix_projector_residual (q : V →ₗ[ℂ] U) (f : U →ₗ[ℂ] V) (hf : q.comp f = LinearMap.id) (x : V) :
    x - f (q x) ∈ LinearMap.ker q := by
  rw [LinearMap.mem_ker, map_sub]
  have h := congrArg (fun L : U →ₗ[ℂ] U => L (q x)) hf
  change q (f (q x)) = q x at h
  rw [h, sub_self]

end BMSZ.Counting.JInduction
