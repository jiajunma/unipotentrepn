import CombUnipotent.CountingProof.WeylFibre

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Every map through the quotient vanishes on its kernel. -/
theorem matrix_composite_kernel (q : V →ₗ[ℂ] U) (T : U →ₗ[ℂ] Z) : LinearMap.ker q ≤ LinearMap.ker (T.comp q) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [LinearMap.comp_apply, hx, T.map_zero]

end BMSZ.Counting.JInduction
