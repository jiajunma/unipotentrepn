import CombUnipotent.LeviExtension.LatticeAxis

/-! # A finite test for generation of a local parameter lattice -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

namespace ParameterLattice

theorem finite_orbits (M : HC s X) (T : Finset X) :
    ∃ U : Submodule ℂ X, M.Stable U ∧ FiniteDimensional ℂ U ∧ (T : Set X) ⊆ U := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨⊥,?_,inferInstance,by simp⟩
    rintro g x hx
    simp only [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  | @insert x T _ ih =>
    obtain ⟨U,hu,_,hs⟩ := ih
    obtain ⟨W,hw,_,hx⟩ := M.orbit x
    refine ⟨U ⊔ W,hu.sup hw,inferInstance,?_⟩
    rw [Finset.coe_insert]
    exact Set.insert_subset (show x ∈ U ⊔ W from (le_sup_right : W ≤ U ⊔ W) hx)
      (fun _ hy ↦ (le_sup_left : U ≤ U ⊔ W) (hs hy))

open Columns
variable [Module Scalars X] {L : ParameterLattice M}

namespace Axis

/-- Test generation on coefficient submodules inside the ambient space.
The compact span of the finite set is taken inside the smaller lattice. -/
theorem generated_of_finite (B : L.Axis Scalars) (S : Finset X)
    (hS : (S : Set X) ⊆ L.A)
    (h : ∀ P : Submodule Scalars X, (S : Set X) ⊆ P →
      (∀ a x, x ∈ P → M.D a x ∈ P) → (L.A : Set X) ⊆ P) : B.Generated := by
  classical
  let u : {x // x ∈ S} → L.A := fun x ↦ ⟨x.val,hS x.prop⟩
  obtain ⟨U,hu,hf,hs⟩ := finite_orbits (HC.sub L.invariant) (S.attach.image u)
  refine ⟨U,hu,hf,?_⟩
  intro T ht hr
  let P : Submodule Scalars X :=
    { carrier := T.val.map L.A.subtype
      zero_mem' := Submodule.zero_mem _
      add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
      smul_mem' := by
        rintro r _ ⟨x,hx,rfl⟩
        exact ⟨_,hr r x hx,rfl⟩ }
  have hs' : (S : Set X) ⊆ P := by
    intro x hx
    have hx' : u ⟨x,hx⟩ ∈ U := hs (Finset.mem_image_of_mem u (Finset.mem_attach _ _))
    exact ⟨_,ht hx',rfl⟩
  have hd : ∀ a x, x ∈ P → M.D a x ∈ P := by
    rintro a _ ⟨x,hx,rfl⟩
    exact ⟨_,T.prop.2 a x hx,rfl⟩
  intro x
  obtain ⟨y,hy,he⟩ := h P hs' hd x.prop
  exact (show y = x from Subtype.ext he) ▸ hy

end Axis
end ParameterLattice
end BMSZ.Theory.LeviExtension
