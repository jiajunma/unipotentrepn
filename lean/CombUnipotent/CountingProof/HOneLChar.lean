import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple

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

/-- Trace of a transported twist at an image element. -/
theorem twistAcross_character (e : W ≃* W') (χ : W →* ℂ) [FiniteDimensional ℂ V]
    (X : Representation ℂ W V) (g : W) :
    (twistAcross e χ X).character (e g) = χ g * X.character g := by
  change (twist χ X).character (e.symm (e g)) = χ g * X.character g
  rw [e.symm_apply_apply, char_twist]

end BMSZ.Counting.Hecke
