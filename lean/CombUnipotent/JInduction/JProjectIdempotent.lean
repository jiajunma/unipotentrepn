import CombUnipotent.CountingProof.HOneCosSystem
import CombUnipotent.JInduction.Passage
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z V : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup V] [Module ℂ V]

/-- A section and a retraction give an idempotent. -/
theorem subgroup_projection_idempotent (a : U →ₗ[ℂ] Z) (q : Z →ₗ[ℂ] U) (h : q.comp a = LinearMap.id) : (a.comp q).comp (a.comp q) = a.comp q := by
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply]
  have hz : q (a (q z)) = q z := by
    simpa using DFunLike.congr_fun h (q z)
  rw [hz]

end BMSZ.Counting.JInduction
