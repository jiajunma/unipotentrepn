import CombUnipotent.AC.OrbitOnSet
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Extensions of finite modules on the prescribed coordinate support
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

open Orbit

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)

theorem finite_extension (X : ModuleCat.{0} R) (U : Submodule R X)
    (hu : finiteOver ι (ModuleCat.of R U))
    (hq : finiteOver ι (ModuleCat.of R (X ⧸ U))) : finiteOver ι X := by
  let _ : Module B X := Module.compHom X ι.toRingHom
  let _ : Module B U := Module.compHom U ι.toRingHom
  let _ : Module B (X ⧸ U) := Module.compHom (X ⧸ U) ι.toRingHom
  have : Module.Finite B U := hu
  have : Module.Finite B (X ⧸ U) := hq
  let i : U →ₗ[B] X :=
    { toFun := U.subtype
      map_add' := U.subtype.map_add
      map_smul' := fun b ↦ map_smul U.subtype (ι b) }
  let q : X →ₗ[B] (X ⧸ U) :=
    { toFun := U.mkQ
      map_add' := U.mkQ.map_add
      map_smul' := fun b ↦ map_smul U.mkQ (ι b) }
  have he : Function.Exact i q := by
    intro x
    change U.mkQ x = 0 ↔ ∃ y : U, U.subtype y = x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h ↦ ⟨⟨_,h⟩, rfl⟩, fun ⟨y,e⟩ ↦ e ▸ y.prop⟩
  exact Module.Finite.of_exact he U.mkQ_surjective

theorem on_set_extensions (Z : Set (B →ₐ[k] k)) :
    extensionsIn (fun _ ↦ True) (onSet ι Z) := by
  intro X _ U hu hq
  exact ⟨finite_extension ι X U hu.1 hq.1,
    fun x hx ↦ vanish_extension _ U (hu.2 x hx) (hq.2 x hx)⟩

end BMSZ.AC.Rees
