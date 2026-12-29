import CombUnipotent.AC.OrbitPointAction
import Mathlib.RingTheory.Noetherian.Basic

/-! # Finiteness over a Noetherian coordinate ring passes to submodules
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)

theorem finite_subobject [IsNoetherianRing B] {X : ModuleCat.{0} R} (hx : finiteOver ι X) (U : Submodule R X) :
  finiteOver ι (ModuleCat.of R U) := by
  let _ : Module B X := Module.compHom X ι.toRingHom
  let _ : Module B U := Module.compHom U ι.toRingHom
  have : Module.Finite B X := hx
  let f : ↥U →ₗ[B] X :=
    { toFun := fun u => (u : X)
      map_add' := fun x y => rfl
      map_smul' := fun b x => rfl }
  have := isNoetherian_of_injective (f := f) Subtype.val_injective
  change Module.Finite B U
  infer_instance

end BMSZ.AC.Orbit
