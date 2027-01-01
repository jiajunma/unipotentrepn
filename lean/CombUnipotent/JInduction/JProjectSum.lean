import CombUnipotent.CountingProof.HOneCosSystem
import CombUnipotent.JInduction.Passage
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace
import CombUnipotent.JInduction.JProjectTrace
import CombUnipotent.JInduction.JProjectConjugate

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z V : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup V] [Module ℂ V]

/-- The trace of the sum counts the input dimension once per coset. -/
theorem coset_projection_trace [Fintype C] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ U] (e : C × H ≃ G) (S : Representation ℂ G Z) (a : U →ₗ[ℂ] Z) (q : Z →ₗ[ℂ] U) (h : q.comp a = LinearMap.id) : LinearMap.trace ℂ Z (∑ c : C, linHom S S (e (c,1)) (a.comp q)) = (Fintype.card C : ℂ) * (finrank ℂ U : ℂ) := by
  rw [map_sum]
  simp_rw [group_conjugation_trace S (a.comp q), projection_trace a q h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end BMSZ.Counting.JInduction
