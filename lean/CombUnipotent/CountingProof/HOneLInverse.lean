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

/-- Compatible opposite characters give a left inverse on resolution labels. -/
theorem twistLabel_inverse [Fintype W] [Fintype W'] (e : W ≃* W') (χ : W →* ℂ) (S : Resolution W L) (T : Resolution W' L') (ψ : W' →* ℂ) (hc : ∀ g : W, ψ (e g) * χ g = 1) (i : L) : twistLabel e.symm ψ T S (twistLabel e χ S T i) = i := by
  apply Continuation.distinct_index S
  funext g
  have hback :
      (S.action (twistLabel e.symm ψ T S
          (twistLabel e χ S T i))).character g =
        ψ (e g) * (T.action (twistLabel e χ S T i)).character (e g) := by
    simpa using twistLabel_character e.symm ψ T S
      (twistLabel e χ S T i) (e g)
  have hfwd := twistLabel_character e χ S T i g
  rw [hback, hfwd, ← mul_assoc, hc g, one_mul]

end BMSZ.Counting.Hecke
