import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLValue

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

/-- The pulled back target label has the sign twist character. -/
theorem signed_label_pull_character [Fintype W] [Fintype W'] (e : W ≃* W') (S : Resolution W L) (T : Resolution W' L') (i : L) : Representation.character ((T.action (twistLabel e (lengthCharacter cs) S T i)).comp e.toMonoidHom) = (twist (lengthCharacter cs) (S.action i)).character := by
  ext g
  change (T.action (twistLabel e (lengthCharacter cs) S T i)).character (e g) =
    (twist (lengthCharacter cs) (S.action i)).character g
  rw [twistLabel_character e (lengthCharacter cs) S T i g, Wreath.char_twist]

end BMSZ.Counting.Hecke
