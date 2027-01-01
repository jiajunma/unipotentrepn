import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneFCharacter
import CombUnipotent.CountingProof.HOneFReal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inverse invariance on right constituents. -/
theorem simple_character_inverse [Fintype W] {b : W} (hb : cs.IsLongest b) (o g : W) : (rightCell (simpleBasis cs hb) o).character g⁻¹ = (rightCell (simpleBasis cs hb) o).character g := by
  calc
    (rightCell (simpleBasis cs hb) o).character g⁻¹ =
        star ((rightCell (simpleBasis cs hb) o).character g) :=
      finite_character_inverse (rightCell (simpleBasis cs hb) o) g
    _ = (rightCell (simpleBasis cs hb) o).character g :=
      star_right_character cs hb o g

end BMSZ.Counting.Hecke
