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

/-- The complex order of a finite group is nonzero. -/
theorem subgroup_order_ne_zero (H0 : Type) [Group H0] [Fintype H0] : (Fintype.card H0 : ℂ) ≠ 0 := by
  haveI : Nonempty H0 := ⟨1⟩
  exact_mod_cast Fintype.card_ne_zero

end BMSZ.Counting.JInduction
