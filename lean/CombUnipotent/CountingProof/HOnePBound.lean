import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- The sum is bounded by a space bounding every occurring span. -/
theorem rightSpan_le [Fintype W] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) (P : Submodule ℂ (W → ℂ)) (h : ∀ i, cellMultiplicity d i X ≠ 0 → principalSpan d i ≤ P) : rightSpan d X ≤ P := by
  unfold rightSpan
  refine iSup_le fun i => iSup_le fun hi => ?_
  exact h i hi

end BMSZ.Counting.Hecke
