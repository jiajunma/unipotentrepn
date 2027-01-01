import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOnePDegree
import CombUnipotent.CountingProof.HOnePExpand
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- Every regular double cell supports at least one resolution label. -/
theorem label_occurs_at [Fintype W] [Fintype L] (d : Basis W ℂ (W → ℂ)) (S : Resolution W L) (i : W) : ∃ l : L, cellMultiplicity d i (S.action l) ≠ 0 := by
  by_contra h
  have hz : ∀ l : L, cellMultiplicity d i (S.action l) = 0 := by
    intro l
    by_contra hl
    exact h ⟨l, hl⟩
  apply rightCell_degree_ne d i
  rw [rightCell_resolution_expansion d S i 1]
  apply Finset.sum_eq_zero
  intro l hl
  simp [hz l]

end BMSZ.Counting.Hecke
