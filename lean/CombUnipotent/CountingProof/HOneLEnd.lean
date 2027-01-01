import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLProduct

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

/-- The endomorphism dimension is invariant under a transported twist. -/
theorem twistAcross_end [Fintype W] [Fintype W'] (e : W ≃* W') (χ : W →* ℂ) [FiniteDimensional ℂ V] (X : Representation ℂ W V) : finrank ℂ ((twistAcross e χ X).IntertwiningMap (twistAcross e χ X)) = finrank ℂ (X.IntertwiningMap X) := by
  apply Nat.cast_injective (R := ℂ)
  rw [Wreath.mean_hom, Wreath.mean_hom]
  symm
  apply mean_equiv e.toEquiv
  intro g
  change X.character g * X.character g⁻¹ =
    (twistAcross e χ X).character (e g) *
      (twistAcross e χ X).character ((e g)⁻¹)
  exact (twistAcross_pair e χ X g).symm

end BMSZ.Counting.Hecke
