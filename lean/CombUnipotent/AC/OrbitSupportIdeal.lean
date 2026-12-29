import CombUnipotent.AC.OrbitLocalLength
import CombUnipotent.AC.OrbitArtinianQuotient
import CombUnipotent.AC.OrbitLocalAnnihilator
import CombUnipotent.AC.OrbitPointAction
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Submodule

/-! # Generic length is finite under a set-theoretic support bound
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)

/-- The annihilator for the coordinate algebra action, keeping the
whole module including any nilpotent thickening. -/
def coordinateIdeal (X : ModuleCat.{0} R) : Ideal B :=
  letI := Module.compHom X ι.toRingHom
  Module.annihilator B X

theorem coordinate_mem (X : ModuleCat.{0} R) (b : B) :
    b ∈ coordinateIdeal ι X ↔ ∀ m : X, ι b • m = 0 := by
  let := Module.compHom X ι.toRingHom
  exact Module.mem_annihilator (R := B) (M := X)

theorem minimal_length [IsNoetherianRing B] (P : PrimeSpectrum B)
    (I : Ideal B) (hp : P.asIdeal ∈ I.minimalPrimes)
    {X : ModuleCat.{0} R} (hf : finiteOver ι X) (hb : I ≤ (coordinateIdeal ι X).radical) :
    finiteLengthAt ι P X := by
  let := Module.compHom X ι.toRingHom
  have : Module.Finite B X := hf
  exact finite_local (minimal_radical (M := X) P.asIdeal I hp hb)

theorem zero_at_prime (P : PrimeSpectrum B) {X : ModuleCat.{0} R} (hf : finiteOver ι X)
    (hl : finiteLengthAt ι P X) :
    lengthAt ι P X = 0 ↔ ¬ coordinateIdeal ι X ≤ P.asIdeal := by
  let := Module.compHom X ι.toRingHom
  have : Module.Finite B X := hf
  have a := Module.mem_support_iff_of_finite (p := P) (M := X)
  rw [length_zero ι P X hl]
  exact (Module.notMem_support_iff' (p := P) (M := X)).symm.trans (not_congr a)

end BMSZ.AC.Orbit
