import CombUnipotent.CountingProof.HOnePWitness
import CombUnipotent.CountingProof.HOnePAt
import CombUnipotent.CountingProof.HOnePCell
import CombUnipotent.CountingProof.HOneUEquality
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- The witnesses of a principal span are exactly its occurrences. -/
theorem rightSpan_eq_iff [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (i : W) : rightSpan d X = principalSpan d i ↔ cellMultiplicity d i X ≠ 0 := by
  constructor
  · intro h
    obtain ⟨j, hj, hspan⟩ := rightSpan_witness d X
    have hprin : principalSpan d i = principalSpan d j := h.symm.trans hspan
    have hmem : i ∈ regularCell d j :=
      (principalSpan_eq_iff d j i).mp hprin
    rw [regularCell_of_occurrence d X j hj] at hmem
    exact hmem
  · intro hi
    exact rightSpan_at d X i hi

end BMSZ.Counting.Hecke
