import CombUnipotent.CountingProof.HOnePWitness
import CombUnipotent.CountingProof.HOnePRecover
import CombUnipotent.CountingProof.HOnePEqual
import CombUnipotent.CountingProof.HOnePFamily
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Classes are characterized by their complete sets of occurrences. -/
theorem right_family_occurrences [Fintype W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]
    (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible]
    (Y : Representation ℂ W U) [Y.IsIrreducible] :
    (ConstituentOrder d X Y ∧ ConstituentOrder d Y X) ↔
      {i : W | cellMultiplicity d i X ≠ 0} = {i : W | cellMultiplicity d i Y ≠ 0} := by
  constructor
  · intro h
    have hspan : rightSpan d X = rightSpan d Y := (right_mutual_iff d X Y).mp h
    apply Set.ext
    intro i
    simp only [Set.mem_setOf_eq]
    rw [← rightSpan_eq_iff d X i, ← rightSpan_eq_iff d Y i, hspan]
  · intro h
    obtain ⟨i, hiX, -⟩ := rightSpan_witness d X
    have hiY : cellMultiplicity d i Y ≠ 0 := by
      have hmem := (Set.ext_iff.mp h i).mp hiX
      exact hmem
    exact (right_family_iff d X Y).mpr ⟨i, hiX, hiY⟩

end BMSZ.Counting.Hecke
