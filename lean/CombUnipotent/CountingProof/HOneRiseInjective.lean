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

/-- The complementary index map is injective. -/
theorem dualIndices_injective (f : B ≃ B') : Function.Injective (dualIndices f) := by
  intro S T h
  have h' := congrArg (dualIndices f.symm) h
  simpa only [dualIndices_reverse] using h'

end BMSZ.Counting.Hecke
