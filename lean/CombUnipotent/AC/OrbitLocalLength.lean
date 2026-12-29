import CombUnipotent.AC.OrbitLocalExact
import CombUnipotent.AC.OrbitLocalZero
import CombUnipotent.AC.OrbitLocalSum
import CombUnipotent.AC.OrbitOpenLength
import Mathlib.RingTheory.Support

/-! # Lengths of operator modules localized over the coordinate algebra
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R) (P : PrimeSpectrum B)

/-- Length as a module over the local ring of the coordinate algebra.
The operator ring itself need not be commutative. -/
def lengthAt (X : ModuleCat.{0} R) : ℕ :=
  letI := Module.compHom X ι.toRingHom
  (Module.length (Localization P.asIdeal.primeCompl)
    (LocalizedModule P.asIdeal.primeCompl X)).toNat

def finiteLengthAt (X : ModuleCat.{0} R) : Prop :=
  letI := Module.compHom X ι.toRingHom
  IsFiniteLength (Localization P.asIdeal.primeCompl) (LocalizedModule P.asIdeal.primeCompl X)

theorem length_add (X : ModuleCat.{0} R) (U : Submodule R X)
    (hu : finiteLengthAt ι P (ModuleCat.of R U))
    (hq : finiteLengthAt ι P (ModuleCat.of R (X ⧸ U))) :
    lengthAt ι P X = lengthAt ι P (ModuleCat.of R U) + lengthAt ι P (ModuleCat.of R (X ⧸ U)) := by
  let := Module.compHom X ι.toRingHom
  let := Module.compHom U ι.toRingHom
  let := Module.compHom (X ⧸ U) ι.toRingHom
  let f : U →ₗ[B] X :=
    { U.subtype.toAddMonoidHom with map_smul' := fun b u ↦ U.subtype.map_smul (ι b) u }
  let g : X →ₗ[B] (X ⧸ U) :=
    { U.mkQ.toAddMonoidHom with map_smul' := fun b u ↦ U.mkQ.map_smul (ι b) u }
  exact localized_length_nat P.asIdeal.primeCompl (M := X) (L := U) (N := X ⧸ U) hu hq
    (localized_length_add P.asIdeal.primeCompl f g U.subtype_injective U.mkQ_surjective
      (LinearMap.exact_subtype_mkQ U))

theorem length_zero (X : ModuleCat.{0} R) (h : finiteLengthAt ι P X) :
    lengthAt ι P X = 0 ↔ ∀ m : X, ∃ b ∉ P.asIdeal, ι b • m = 0 := by
  let := Module.compHom X ι.toRingHom
  exact localized_length_zero P.asIdeal.primeCompl (M := X) h

end BMSZ.AC.Orbit
