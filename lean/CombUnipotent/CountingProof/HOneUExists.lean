import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUTotal
import CombUnipotent.CountingProof.HOneUDegree
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Some diagonal coefficient is nonzero for each simple right type. -/
theorem regularDiagonal_exists [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] : ∃ i : W, regularDiagonal d X i ≠ 0 := by
  by_contra h
  have hsum : (∑ i : W, regularDiagonal d X i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hi_ne
    exact h ⟨i, hi_ne⟩
  rw [regularDiagonal_total d X] at hsum
  exact (mul_ne_zero (OAI.Saxl.complex_card_ne_zero W) (irreducible_character_one_ne X)) hsum

end BMSZ.Counting.Hecke
