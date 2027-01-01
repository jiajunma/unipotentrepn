import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLLeft
import CombUnipotent.CountingProof.HOneLRight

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

/-- Signed transport is a bijection of the entire label sets. -/
theorem signed_label_bijective [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L) (T : Resolution W' L') : Function.Bijective (twistLabel e (lengthCharacter cs) S T) := by
  constructor
  · intro i j h
    have h' := congrArg (twistLabel e.symm (lengthCharacter cs') T S) h
    rw [signed_label_left cs cs' e f hs S T i,
      signed_label_left cs cs' e f hs S T j] at h'
    exact h'
  · intro j
    exact ⟨twistLabel e.symm (lengthCharacter cs') T S j,
      signed_label_right cs cs' e f hs S T j⟩

end BMSZ.Counting.Hecke
