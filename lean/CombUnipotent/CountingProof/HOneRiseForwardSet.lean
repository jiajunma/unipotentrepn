import CombUnipotent.CountingProof.HOneRiseReverseSet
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

/-- Inverse complementary transport followed by transport is the identity. -/
theorem dualIndices_forward (f : B ≃ B') (Z : Set B) : dualIndices f (dualIndices f.symm Z) = Z := by
  simpa using (dualIndices_reverse f.symm Z)

end BMSZ.Counting.Hecke
