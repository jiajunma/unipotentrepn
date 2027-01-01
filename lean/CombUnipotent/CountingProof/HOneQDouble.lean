import CombUnipotent.CountingProof.HeckeCellCharacter

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The mixed component is the actual double cell. -/
theorem component_eq_double [Fintype W] (d : Basis W ℂ (W → ℂ)) (o i : W) :
    i ∈ Wall.cell (doubleAction W) d o ↔
      i ∈ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) d o := by
  simp only [Wall.cell, Wall.double, Set.mem_setOf_eq]
  rw [Wall.mixed (doubleAction W) (c := d), Wall.mixed (doubleAction W) (c := d)]

end BMSZ.Counting.Hecke
