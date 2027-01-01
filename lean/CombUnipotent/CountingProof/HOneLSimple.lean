import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLEnd

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {M : CoxeterMatrix B} {B' : Type u'} {M' : CoxeterMatrix B'}
variable {W W' : Type} [Group W] [Group W']
variable (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
variable {L L' : Type} [Fintype L] [Fintype L']
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- The transported twist of a simple action is simple. -/
theorem twistAcross_simple [Fintype W] [Fintype W'] (e : W ≃* W') (χ : W →* ℂ) [FiniteDimensional ℂ V] (X : Representation ℂ W V) (h : X.IsIrreducible) : (twistAcross e χ X).IsIrreducible := by
  letI : X.IsIrreducible := h
  apply Wreath.simple_of_end
  rw [twistAcross_end e χ X]
  apply Representation.IsIrreducible.finrank_intertwiningMap_self

end BMSZ.Counting.Hecke
