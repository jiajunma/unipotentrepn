import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Expand the right character in terms of the occurrence dimensions. -/
theorem rightCell_resolution_expansion [Fintype W] [Fintype L] (d : Basis W ℂ (W → ℂ)) (S : Resolution W L) (i g : W) :
    (rightCell d i).character g = ∑ l : L, (cellMultiplicity d i (S.action l) : ℂ) * (S.action l).character g := by
  rw [S.expansion (rightCell d i) g]
  apply Finset.sum_congr rfl
  intro l _
  rw [cellMultiplicity_resolution S d i l]

end BMSZ.Counting.Hecke
