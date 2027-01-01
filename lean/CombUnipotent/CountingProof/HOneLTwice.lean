import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLLeft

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

/-- For the same system the label map is an involution. -/
theorem signed_label_involutive [Fintype W] (S : Resolution W L) : Function.Involutive (twistLabel (MulEquiv.refl W) (lengthCharacter cs) S S) := by
  intro i
  simpa using signed_label_left cs cs (MulEquiv.refl W) (Equiv.refl B)
    (by intro j; rfl) S S i

end BMSZ.Counting.Hecke
