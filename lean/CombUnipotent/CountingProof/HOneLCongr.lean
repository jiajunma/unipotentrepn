import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneFMean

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

/-- Cell multiplicities depend only on the character of a test representation. -/
theorem cellMultiplicity_of_character [Fintype W] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ U] (d : Basis W ℂ (W → ℂ)) (o : W)
    (X : Representation ℂ W V) (Y : Representation ℂ W U)
    (h : X.character = Y.character) :
    cellMultiplicity d o X = cellMultiplicity d o Y := by
  have hcast : (cellMultiplicity d o X : ℂ) = (cellMultiplicity d o Y : ℂ) := by
    rw [cellMultiplicity_mean d o X, cellMultiplicity_mean d o Y, h]
  exact_mod_cast hcast

end BMSZ.Counting.Hecke
