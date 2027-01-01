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

/-- Trace is constant under the conjugation action. -/
theorem group_conjugation_trace [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (L : Module.End ℂ Z) (g : G) : LinearMap.trace ℂ Z (linHom S S g L) = LinearMap.trace ℂ Z L := by
  change LinearMap.trace ℂ Z ((S g).comp (L.comp (S g⁻¹))) = LinearMap.trace ℂ Z L
  rw [LinearMap.trace_comp_comm' (L.comp (S g⁻¹)) (S g)]
  have hmul : (S g⁻¹).comp (S g) = LinearMap.id := by
    change S g⁻¹ * S g = 1
    rw [← map_mul]
    simp
  have hlin : (L.comp (S g⁻¹)).comp (S g) = L := by
    ext z
    change L (((S g⁻¹).comp (S g)) z) = L z
    simp only [hmul, LinearMap.id_apply]
  rw [hlin]

end BMSZ.Counting.JInduction
