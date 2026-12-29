import CombUnipotent.AC.OrbitPointAction
import Mathlib.RingTheory.Finiteness.Prod

/-! # Finiteness over coordinates passes to products
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)

theorem finite_product {X Y : ModuleCat.{0} R} (hx : finiteOver ι X) (hy : finiteOver ι Y) :
  finiteOver ι (ModuleCat.of R (X × Y)) := by
  let _ : Module B X := Module.compHom X ι.toRingHom
  let _ : Module B Y := Module.compHom Y ι.toRingHom
  have : Module.Finite B X := hx
  have : Module.Finite B Y := hy
  exact (inferInstance : Module.Finite B (X × Y))

end BMSZ.AC.Orbit
