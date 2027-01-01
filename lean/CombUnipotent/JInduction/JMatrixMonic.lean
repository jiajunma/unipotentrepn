import CombUnipotent.CountingProof.WeylFibre

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Extension by a split projection is injective on linear maps. -/
theorem matrix_extension_injective (q : V →ₗ[ℂ] U) (f : U →ₗ[ℂ] V) (hf : q.comp f = LinearMap.id) : Function.Injective (fun T : U →ₗ[ℂ] Z => T.comp q) := by
  intro T S h
  apply LinearMap.ext
  intro x
  have hx : q (f x) = x := by
    have hx' := congrArg (fun L : U →ₗ[ℂ] U => L x) hf
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hx'
  have h' := congrArg (fun L : V →ₗ[ℂ] Z => L (f x)) h
  simpa only [LinearMap.comp_apply, hx] using h'

end BMSZ.Counting.JInduction
