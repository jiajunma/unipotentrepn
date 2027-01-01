import CombUnipotent.CountingProof.HOneRiseInjective
import CombUnipotent.CountingProof.HOneRiseForwardSet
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

/-- Complementary transport is bijective on the whole power set. -/
theorem dualIndices_bijective (f : B ≃ B') : Function.Bijective (dualIndices f) := by
  constructor
  · exact dualIndices_injective f
  · intro Z
    exact ⟨dualIndices f.symm Z, dualIndices_forward f Z⟩

end BMSZ.Counting.Hecke
