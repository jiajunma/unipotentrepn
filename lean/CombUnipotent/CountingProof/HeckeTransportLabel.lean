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

/-- Select the unique target label of the transported character. -/
def twistLabel [Fintype W] [Fintype W'] (e : W ≃* W') (χ : W →* ℂ)
    (S : Resolution W L) (T : Resolution W' L') (i : L) : L' :=
  Classical.choose (twist_label_unique e χ S T i).exists

end BMSZ.Counting.Hecke
