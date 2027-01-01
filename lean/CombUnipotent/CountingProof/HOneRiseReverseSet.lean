import CombUnipotent.CountingProof.HeckeDescents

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

/-- Complementary transport followed by its inverse is the identity. -/
theorem dualIndices_reverse (f : B ≃ B') (Z : Set B') : dualIndices f.symm (dualIndices f Z) = Z := by
  classical
  ext j
  simp [dualIndices]

end BMSZ.Counting.Hecke
