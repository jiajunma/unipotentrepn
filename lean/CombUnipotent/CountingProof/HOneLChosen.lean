import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HeckeTransportLabel
import CombUnipotent.CountingProof.HOneLUnique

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

/-- The chosen label has the transported character. -/
theorem twistLabel_spec [Fintype W] [Fintype W'] (e : W ≃* W') (χ : W →* ℂ)
    (S : Resolution W L) (T : Resolution W' L') (i : L) :
    (T.action (twistLabel e χ S T i)).character =
      (twistAcross e χ (S.action i)).character := by
  unfold twistLabel
  exact Classical.choose_spec (twist_label_unique e χ S T i).exists

end BMSZ.Counting.Hecke
