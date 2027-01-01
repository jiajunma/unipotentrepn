import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneQCharacter

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The right character on a component. -/
theorem rightCell_character [Fintype W] (d : Basis W ℂ (W → ℂ)) (o g : W) :
    (rightCell d o).character g = ∑ i : W, rightDiagonal d o g i := by
  exact componentAction_character (doubleAction W) d o (1, g)

end BMSZ.Counting.Hecke
