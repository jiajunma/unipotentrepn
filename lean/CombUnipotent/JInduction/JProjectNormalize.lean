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

/-- Normalized trace recovers any scalar endomorphism including on the zero space. -/
theorem scalar_endomorphism_trace_ratio [FiniteDimensional ℂ Z] (L : Module.End ℂ Z) (u t : ℂ) (hu : L = u • (LinearMap.id : Module.End ℂ Z)) (ht : LinearMap.trace ℂ Z L = t) : L = (t / (finrank ℂ Z : ℂ)) • (LinearMap.id : Module.End ℂ Z) := by
  by_cases hfin : finrank ℂ Z = 0
  · haveI : Subsingleton Z := by
      simpa only [Module.finrank_zero_iff] using hfin
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  · have hcast : (finrank ℂ Z : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hfin
    rw [hu, map_smul, LinearMap.trace_id, smul_eq_mul] at ht
    have hu' : u = t / (finrank ℂ Z : ℂ) := (eq_div_iff hcast).2 ht
    rw [hu'] at hu
    exact hu

end BMSZ.Counting.JInduction
