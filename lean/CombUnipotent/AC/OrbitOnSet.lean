import CombUnipotent.AC.OrbitFiniteImage
import CombUnipotent.AC.OrbitFiniteProduct
import CombUnipotent.AC.OrbitFiniteSubmodule

/-! # Finite modules supported in a prescribed set of points
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)
    (Z : Set (B →ₐ[k] k))

/-- All modules with finite coordinate module and support inside $Z$.
The coordinate map need not have central image in the operator ring. -/
def onSet (X : ModuleCat.{0} R) : Prop :=
  finiteOver ι X ∧ ∀ x, x ∉ Z → vanishes (denominators ι x) X

theorem onSet_parts [IsNoetherianRing B] : subquotients (onSet ι Z) := by
  constructor
  · intro X Y e h
    exact ⟨finite_image ι e.toLinearMap e.surjective h.1, fun x hx ↦
      (vanishes_parts _).1 e (h.2 x hx)⟩
  intro X h U
  refine ⟨⟨finite_subobject ι h.1 U, ?_⟩,
    ⟨finite_image ι U.mkQ U.mkQ_surjective h.1, ?_⟩⟩
  · exact fun x hx ↦ ((vanishes_parts _).2 X (h.2 x hx) U).1
  · exact fun x hx ↦ ((vanishes_parts _).2 X (h.2 x hx) U).2

theorem onSet_product (X Y : ModuleCat.{0} R) (hx : onSet ι Z X) (hy : onSet ι Z Y) :
    onSet ι Z (ModuleCat.of R (X × Y)) :=
  ⟨finite_product ι hx.1 hy.1, fun x h ↦ denominator_product ι x (hx.2 x h) (hy.2 x h)⟩

theorem onSet_zero (X : ModuleCat.{0} R) (h : Subsingleton X) : onSet ι Z X := by
  refine ⟨?_,fun _ _ ↦ vanishes_zero _ X h⟩
  let := Module.compHom X ι.toRingHom
  change Module.Finite B X
  infer_instance

end BMSZ.AC.Orbit
