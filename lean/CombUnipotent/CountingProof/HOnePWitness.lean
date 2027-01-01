import CombUnipotent.CountingProof.HOnePAt
import CombUnipotent.CountingProof.HOneUOccurs
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Every irreducible gives an actual principal span. -/
theorem rightSpan_witness [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] : ∃ i : W, cellMultiplicity d i X ≠ 0 ∧ rightSpan d X = principalSpan d i := by
  obtain ⟨i, hi⟩ := cellMultiplicity_exists d X
  exact ⟨i, hi, rightSpan_at d X i hi⟩

end BMSZ.Counting.Hecke
