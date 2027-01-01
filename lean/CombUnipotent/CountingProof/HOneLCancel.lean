import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneFEvaluate
import CombUnipotent.CountingProof.HOneFSquare
import CombUnipotent.CountingProof.HOneTParity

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

/-- The two length signs are compatible inverse characters. -/
theorem identified_length_signs (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (g : W) : lengthCharacter cs' (e g) * lengthCharacter cs g = 1 := by
  rw [lengthCharacter_apply cs' (e g), transport_complexSign cs cs' e f hs g,
    ← lengthCharacter_apply cs g]
  exact lengthCharacter_square cs g

end BMSZ.Counting.Hecke
