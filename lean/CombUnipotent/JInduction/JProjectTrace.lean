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

/-- Trace of a split projection equals the dimension of the input. -/
theorem projection_trace [FiniteDimensional ℂ Z] [FiniteDimensional ℂ U]
    (a : U →ₗ[ℂ] Z) (q : Z →ₗ[ℂ] U) (h : q.comp a = LinearMap.id) :
    LinearMap.trace ℂ Z (a.comp q) = (finrank ℂ U : ℂ) := by
  rw [LinearMap.trace_comp_comm' q a, h, LinearMap.trace_id]

end BMSZ.Counting.JInduction
