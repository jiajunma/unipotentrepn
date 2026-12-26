import CombUnipotent.CountingProof.CyclicMetric
import Mathlib.RepresentationTheory.Maschke

/-! # Extracting a simple summand of the restricted representation -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv LinearMap Representation

variable {I J V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

structure Summand (φ : Perm J →* Perm I) (ρ : Representation ℂ (Perm I) V)
    (σ : Representation ℂ (Perm J) W) where
  i : W →ₗ[ℂ] V
  p : V →ₗ[ℂ] W
  pi : ∀ w, p (i w) = w
  incl : ∀ g w, i (σ g w) = ρ (φ g) (i w)
  proj : ∀ g v, p (ρ (φ g) v) = σ g (p v)

theorem nontrivial (ρ : Representation ℂ (Perm I) V) [ρ.IsIrreducible] : Nontrivial V := by
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (Perm I)) ρ.asModule
  exact ρ.asModuleEquiv.injective.nontrivial

theorem exists_summand [Fintype J] [FiniteDimensional ℂ V]
    (φ : Perm J →* Perm I) (ρ : Representation ℂ (Perm I) V) [ρ.IsIrreducible] :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (σ : Representation ℂ (Perm J) W), σ.IsIrreducible ∧ Nonempty (Summand φ ρ σ) := by
  classical
  let r : Representation ℂ (Perm J) V := ρ.comp φ
  let A := MonoidAlgebra ℂ (Perm J)
  have := nontrivial ρ
  have : Nontrivial r.asModule := r.asModuleEquiv.symm.injective.nontrivial
  have : NeZero (Nat.card (Perm J) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨U,hU⟩ := IsSemisimpleModule.exists_simple_submodule A r.asModule
  obtain ⟨p,hp⟩ := MonoidAlgebra.exists_leftInverse_of_injective U.subtype U.ker_subtype
  let W := RestrictScalars ℂ A U
  let ag : AddCommGroup W := inferInstance
  let am : AddCommMonoid W := ag.toAddCommMonoid
  let mod : @Module ℂ W _ am := RestrictScalars.module ℂ A U
  let σ : Representation ℂ (Perm J) W := Representation.ofModule U
  let i : W →ₗ[ℂ] V := {
    toFun w := r.asModuleEquiv (U.subtype (show U from w))
    map_add' _ _ := rfl
    map_smul' c w := by
      change r.asModuleEquiv (U.subtype (algebraMap ℂ A c • (show U from w))) = _
      rw [map_smul,algebraMap_smul,map_smul]
      rfl }
  let q : V →ₗ[ℂ] W := {
    toFun v := p (r.asModuleEquiv.symm v)
    map_add' v w := p.map_add _ _
    map_smul' c v := by
      change p (r.asModuleEquiv.symm (c • v)) =
        algebraMap ℂ A c • p (r.asModuleEquiv.symm v)
      rw [r.asModuleEquiv_symm_map_smul,map_smul] }
  have hpi (w : W) : q (i w) = w := LinearMap.congr_fun hp (show U from w)
  have hw : FiniteDimensional ℂ W := Module.Finite.of_injective i (Function.LeftInverse.injective hpi)
  refine ⟨W,ag,mod,hw,σ,(isSimpleModule_iff_irreducible_ofModule U).mp hU,⟨i,q,hpi,?_,?_⟩⟩
  · intro g w
    change r.asModuleEquiv (U.subtype ((MonoidAlgebra.of ℂ (Perm J) g) • (show U from w))) =
      r g (i w)
    rw [map_smul,r.asModuleEquiv_map_smul,r.asAlgebraHom_of]
    rfl
  · intro g v
    change p (r.asModuleEquiv.symm (r g v)) =
      (MonoidAlgebra.of ℂ (Perm J) g) • p (r.asModuleEquiv.symm v)
    rw [r.asModuleEquiv_symm_map_rho,map_smul]

end BMSZ.Counting.Paired
