import CombUnipotent.CountingProof.HeckeComponentAction
import CombUnipotent.CountingProof.HeckeCellBasis

/-! # The right representation on a double cell of the regular action -/

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {W : Type} [Group W] [Fintype W]

/-- Form the component for the whole product, then restrict to the right factor. -/
abbrev rightCell (d : Basis W ℂ (W → ℂ)) (o : W) :
    Representation ℂ W (Component (doubleAction W) d o → ℂ) :=
  Wall.rhs (componentAction (doubleAction W) d o)

/-- Diagonal entry for the character sum, extended by zero off the double cell. -/
def rightDiagonal (d : Basis W ℂ (W → ℂ)) (o g i : W) : ℂ :=
  componentDiagonal (doubleAction W) d o (1, g) i

end BMSZ.Counting.Hecke
