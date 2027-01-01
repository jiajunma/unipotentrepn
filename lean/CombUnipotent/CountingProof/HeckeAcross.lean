import CombUnipotent.CountingProof.HeckeRightType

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

/-- Pull a twisted representation along the inverse group identification. -/
def twistAcross (e : W ≃* W') (χ : W →* ℂ) (X : Representation ℂ W V) :
    Representation ℂ W' V :=
  (twist χ X).comp e.symm.toMonoidHom

end BMSZ.Counting.Hecke
