import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLSimple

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

/-- A transported simple character occurs under a unique target index. -/
theorem twist_label_unique [Fintype W] [Fintype W'] (e : W ≃* W') (χ : W →* ℂ) (S : Resolution W L) (T : Resolution W' L') (i : L) : ∃! j, (T.action j).character = (twistAcross e χ (S.action i)).character := by
  apply unique_index T (twistAcross e χ (S.action i))
  exact twistAcross_simple e χ (S.action i) (S.simple i)

end BMSZ.Counting.Hecke
