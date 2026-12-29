import CombUnipotent.AC.OrbitFibreFinite
import CombUnipotent.AC.OrbitFibreNonzero
import CombUnipotent.AC.OrbitPointComparison

/-! # Scalar comparison at an algebraic point of a finite module
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R) (x : B →ₐ[k] k)

theorem geometric_scalar [IsAlgClosed k] {U Y : ModuleCat.{0} R}
    (hu : finiteOver ι U) (hy : finiteOver ι Y)
    (ht : elementary (vanishes (denominators ι x)) Y) (f g : U →ₗ[R] Y)
    (hf : away (vanishes (denominators ι x)) f) (hg : away (vanishes (denominators ι x)) g) :
    ∃ a : Y ≃ₗ[R] Y, vanishes (denominators ι x) (ModuleCat.of R (f - a.toLinearMap.comp g).range) := by
  let : Module k U := Module.compHom U (algebraMap k R)
  let : Module k Y := Module.compHom Y (algebraMap k R)
  let : IsScalarTower k R U := IsScalarTower.of_compHom k R U
  let : IsScalarTower k R Y := IsScalarTower.of_compHom k R Y
  let : SMulCommClass k R Y := ⟨fun c r y ↦ by
    rw [← IsScalarTower.algebraMap_smul R c, ← IsScalarTower.algebraMap_smul R c,
      ← mul_smul, Algebra.commutes, mul_smul]⟩
  have := finite_at ι x (M := U) hu
  have := finite_at ι x (M := Y) hy
  have := nonzero_at ι x (M := Y) hy ht.1
  exact elementary_comparison k _ (commute_at ι x) ht f g hf hg

end BMSZ.AC.Orbit
