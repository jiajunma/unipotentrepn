import CombUnipotent.CountingProof.WeylFibre
import CombUnipotent.JInduction.JMatrixRestrict
import CombUnipotent.JInduction.JMatrixReduce
import CombUnipotent.JInduction.JMatrixKill

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The extended image consists exactly of the maps killing the kernel. -/
theorem action_matrix_extended [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (a : U →ₗ[ℂ] Z) (ha : Function.Injective a) (q : V →ₗ[ℂ] U) (f : U →ₗ[ℂ] V) (hf : q.comp f = LinearMap.id) (L : V →ₗ[ℂ] Z) : (∃ r : MonoidAlgebra ℂ G, ((S.asAlgebraHom r).comp a).comp q = L) ↔ LinearMap.ker q ≤ LinearMap.ker L := by
  constructor
  · rintro ⟨r, hr⟩
    have h := matrix_composite_kernel q ((S.asAlgebraHom r).comp a)
    rw [hr] at h
    exact h
  · intro hker
    obtain ⟨r, hr⟩ := action_matrix_restriction S hS a ha (L.comp f)
    refine ⟨r, ?_⟩
    exact (congrArg (fun T : U →ₗ[ℂ] Z => T.comp q) hr).trans
      (matrix_kernel_factor q f hf L hker)

end BMSZ.Counting.JInduction
