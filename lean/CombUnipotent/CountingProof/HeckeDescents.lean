import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {L L' : Type}

/-- The increasing simple indices at a vertex, with the convention of C-3.13. -/
def increasingSet (x : W) : Set B := {i | cs.length x < cs.length (x * cs.simple i)}

/-- The complement of the inverse image under an identification of the generators. -/
def dualIndices (f : B ≃ B') (Z : Set B') : Set B := (f ⁻¹' Z)ᶜ

/-- All increasing sets of vertices of a signed regular double cell. -/
def ascentCollection [Fintype W] {b : W} (hb : cs.IsLongest b) (o : W) : Set (Set B) :=
  increasingSet cs '' regularCell (simpleBasis cs hb) o

end BMSZ.Counting.Hecke
