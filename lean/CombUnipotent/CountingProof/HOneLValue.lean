import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLChosen
import CombUnipotent.CountingProof.HOneLChar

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

/-- An image character is the prescribed twist on every group element. -/
theorem twistLabel_character [Fintype W] [Fintype W'] (e : W ≃* W') (χ : W →* ℂ)
    (S : Resolution W L) (T : Resolution W' L') (i : L) (g : W) :
    (T.action (twistLabel e χ S T i)).character (e g) =
      χ g * (S.action i).character g := by
  rw [twistLabel_spec]
  exact twistAcross_character e χ (S.action i) g

end BMSZ.Counting.Hecke
