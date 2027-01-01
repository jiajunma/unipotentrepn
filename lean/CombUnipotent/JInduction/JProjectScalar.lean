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

/-- An invariant endomorphism of a complex simple representation is scalar. -/
theorem simple_conjugation_scalar [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (L : Module.End ℂ Z) (h : ∀ g, linHom S S g L = L) : ∃ t : ℂ, L = t • (LinearMap.id : Module.End ℂ Z) := by
  classical
  letI : S.IsIrreducible := hS
  obtain ⟨t, ht⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := S)).surjective
      (Representation.invariantsEquivIntertwiningMap S S ⟨L, h⟩)
  refine ⟨t, ?_⟩
  have ht' := congrArg (fun f : S.IntertwiningMap S => f.toLinearMap) ht
  exact ht'.symm

end BMSZ.Counting.JInduction
