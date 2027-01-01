import CombUnipotent.CountingProof.HOneCosSystem
import CombUnipotent.JInduction.Passage
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace
import CombUnipotent.JInduction.JProjectScalar
import CombUnipotent.JInduction.JProjectNormalize

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z V : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup V] [Module ℂ V]

/-- The trace determines the scalar on a simple target. -/
theorem coset_scalar_of_trace [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (L : Module.End ℂ Z) (t : ℂ) (h : ∀ g, linHom S S g L = L) (ht : LinearMap.trace ℂ Z L = t) : L = (t / (finrank ℂ Z : ℂ)) • (LinearMap.id : Module.End ℂ Z) := by
  obtain ⟨u, hu⟩ := simple_conjugation_scalar S hS L h
  exact scalar_endomorphism_trace_ratio L u t hu ht

end BMSZ.Counting.JInduction
