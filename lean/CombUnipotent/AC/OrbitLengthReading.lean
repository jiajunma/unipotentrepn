import CombUnipotent.AC.OrbitLocalIso
import CombUnipotent.AC.OrbitGenericLength
import CombUnipotent.AC.OrbitClosedClass

/-! # Generic length as an additive reading of the ambient class
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

universe w

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R) (P : PrimeSpectrum B)

theorem length_iso {X Y : ModuleCat.{0} R} (e : X ≃ₗ[R] Y) :
    lengthAt ι P X = lengthAt ι P Y := by
  let := Module.compHom X ι.toRingHom
  let := Module.compHom Y ι.toRingHom
  let f : X ≃ₗ[B] Y :=
    { e.toAddEquiv with map_smul' := fun b m ↦ map_smul e (ι b) m }
  exact congrArg ENat.toNat (localized_length_iso P.asIdeal.primeCompl f)

theorem same_length {D S : ModuleCat.{0} R → Prop} {X Y : ModuleCat.{0} R}
    (h : openLength D S (lengthAt ι P)) (eq : sameClass.{w} D X Y) :
    lengthAt ι P X = lengthAt ι P Y := by
  let l (M : ModuleCat.{0} R) : ULift.{w} ℤ := ⟨lengthAt ι P M⟩
  have ha : additive D l := by
    constructor
    · intro A B e
      simp only [l, length_iso ι P e]
    intro A hA U
    apply ULift.ext
    change (↑(lengthAt ι P A) : ℤ) = ↑(lengthAt ι P _) + ↑(lengthAt ι P _)
    rw [(h A hA).2 U, Nat.cast_add]
  have t := congrArg ULift.down (eq _ l ha)
  exact Nat.cast_injective (R := ℤ) t

end BMSZ.AC.Orbit
