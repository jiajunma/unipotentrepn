import CombUnipotent.Annihilator.Blocks
import Mathlib.Algebra.FreeAlgebra

/-! # Stable spaces and morphisms for generated actions
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.HCModule
open Module Wall
open scoped Classical

theorem stable_lift {ι V : Type} [AddCommGroup V] [Module ℂ V] (f : ι → Module.End ℂ V) (U : Submodule ℂ V) (hf : ∀ i, ∀ v ∈ U, f i v ∈ U) :
  ∀ a : FreeAlgebra ℂ ι, ∀ v ∈ U, FreeAlgebra.lift ℂ f a v ∈ U := by
  intro a
  induction a using FreeAlgebra.induction with
  | grade0 r =>
      intro v hv
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        Module.End.one_apply]
      exact U.smul_mem r hv
  | grade1 i =>
      intro v hv
      rw [FreeAlgebra.lift_ι_apply]
      exact hf i v hv
  | mul a b ha hb =>
      intro v hv
      rw [map_mul, Module.End.mul_apply]
      exact ha _ (hb v hv)
  | add a b ha hb =>
      intro v hv
      rw [map_add, LinearMap.add_apply]
      exact U.add_mem (ha v hv) (hb v hv)

theorem map_lift {ι V : Type} [AddCommGroup V] [Module ℂ V] (f : ι → Module.End ℂ V) {W : Type} [AddCommGroup W] [Module ℂ W] (g : ι → Module.End ℂ W) (e : V →ₗ[ℂ] W) (hf : ∀ i v, e (f i v) = g i (e v)) :
  ∀ a : FreeAlgebra ℂ ι, ∀ v, e (FreeAlgebra.lift ℂ f a v) = FreeAlgebra.lift ℂ g a (e v) := by
  intro a
  induction a using FreeAlgebra.induction with
  | grade0 r =>
      intro v
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, LinearMap.smul_apply,
        Module.End.one_apply, Module.End.one_apply, map_smul]
  | grade1 i =>
      intro v
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, hf]
  | mul a b ha hb =>
      intro v
      simp only [map_mul, Module.End.mul_apply]
      rw [ha, hb]
  | add a b ha hb =>
      intro v
      rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, LinearMap.add_apply]

theorem relations_map {U : Type} [Ring U] [Algebra ℂ U] (M N : Fibre U) (e : M.V ≃ₗ[ℂ] N.V) (he : ∀ a v, e (M.d a v) = N.d a (e v)) (v : M.V) :
  PBW.relations M v = PBW.relations N (e v) := by
  ext a
  change M.d a v = 0 ↔ N.d a (e v) = 0
  constructor
  · intro h
    rw [← he, h, map_zero]
  · intro h
    apply e.injective
    rw [map_zero, he]
    exact h

end BMSZ.Counting.Continuation.AV.HCModule
