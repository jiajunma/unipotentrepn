import CombUnipotent.AC.ReesFibreClass
import CombUnipotent.AC.ReesRestrictionZero
import Mathlib.Analysis.Complex.Basic

/-! # The quotient projection with the joint operator action
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A R M : Type} [Ring A] [Ring R] [Algebra ℂ A] [Algebra ℂ R]
    [AddCommGroup M] [Module A M]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ) (p q : End A M) (h : Commute p q)
    (hz : killed σ.toRingHom (finalFibre p q h))

def axisProjection : underlying (algebraMap ℂ A) (ModuleCat.of A M) →ₗ[ℂ]
    underlying (algebraMap ℂ R) (atZero σ.toRingHom hs (finalFibre p q h) hz) :=
  (identityAtZero σ hs hz).comp (forgetMap (algebraMap ℂ A)
    (X := ModuleCat.of A M) (Y := finalFibre p q h) (specialize p q h))

theorem axis_projection_onto :
    Function.Surjective (axisProjection σ hs p q h hz) := specialize_surjective p q h

theorem axis_projection_smul (a : A) (x : M) :
    axisProjection σ hs p q h hz (a • x : M) =
      Module.toAddMonoidEnd R (atZero σ.toRingHom hs (finalFibre p q h) hz) (σ a)
        (axisProjection σ hs p q h hz x) := by
  change specialize p q h (a • x) = _
  rw [map_smul]
  exact (smul_zero_action σ.toRingHom hs hz a (specialize p q h x)).symm

end BMSZ.AC.Rees
