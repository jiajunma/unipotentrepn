import CombUnipotent.LeviExtension.BlockClear

/-! # Surjectivity of the unit evaluation on the enlarged lattice -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y X : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [AddCommGroup X] [Module ℂ X] {P : Submodule Plane Y}
    {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)]
    {π : ∀ j, Y →ₗ[Plane] (ι j → Plane)} {b : ∀ j, (ι j → Plane) →ₗ[Plane] Y}

/-- Evaluating a cleared representative gives the very same value at the
unit point. Only a finite sum of lifted compact blocks is needed. -/
theorem inducing_onto (a : Y →ₗ[ℂ] X) (ha : Function.Surjective a)
    (ht : ∀ y, a (t • y) = a y) (hs : ∀ y, a (Columns.s • y) = 0)
    (hS : ∀ y, ∃ S : Finset J, ∑ j ∈ S, b j (π j y) = y)
    (hb : ∀ j y, y ∈ P → b j (π j y) ∈ P) (h : ∀ j, Both (π j) P)
    (x : X) : ∃ y ∈ P, a y = x := by
  classical
  have ht' (n : ℕ) (y : Y) : a (t ^ n • y) = a y := by
    induction n with
    | zero => rw [pow_zero,one_smul]
    | succ n ih => rw [pow_succ',mul_smul,ht,ih]
  obtain ⟨y,rfl⟩ := ha x
  obtain ⟨S,hSy⟩ := hS y
  have lift (j : J) : ∃ w ∈ P, a w = a (b j (π j y)) := by
    obtain ⟨n,z,hz⟩ := block_clear (b j) (h j) (hb j) (π j y)
    exact ⟨_,hz,by rw [map_sub,ht',hs,sub_zero]⟩
  choose w hw he using lift
  refine ⟨∑ j ∈ S, w j,P.sum_mem fun j _ ↦ hw j,?_⟩
  rw [map_sum,← hSy]
  exact (Finset.sum_congr rfl fun j _ ↦ he j).trans (map_sum a _ _).symm

end BMSZ.Theory.LeviExtension.CompactLift
