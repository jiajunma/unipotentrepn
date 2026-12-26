import CombUnipotent.CountingProof.WeylModel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Independent permutation actions generate the whole matrix fibre -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm

variable {I : Type*} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Perm I) V}
  {σ : Representation ℂ (Perm I) W}
open LinearMap Representation
open Module

theorem end_induction {G : Type*} [Group G] [FiniteDimensional ℂ V]
    (r : Representation ℂ G V) [r.IsIrreducible]
    {P : Module.End ℂ V → Prop} (h : ∀ g, P (r g))
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ a : ℂ, ∀ x, P x → P (a • x))
    (A : Module.End ℂ V) : P A := by
  have hf : Function.Surjective r.asAlgebraHom :=
    IsSimpleModule.lsmul_surjective_of_isAlgClosed (A := MonoidAlgebra ℂ G) (V := r.asModule) ℂ
  obtain ⟨x,rfl⟩ := hf A
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [asAlgebraHom_of]; exact h g
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | smul a x hx => rw [map_smul]; exact hs a _ hx

theorem matrix_whole [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (Perm I) V) (σ : Representation ℂ (Perm I) W)
    [ρ.IsIrreducible] [σ.IsIrreducible] (U : Submodule ℂ (V →ₗ[ℂ] W))
    (h : ∀ A ∈ U, ∀ p q, σ q⁻¹ ∘ₗ A ∘ₗ ρ p ∈ U)
    {A : V →ₗ[ℂ] W} (ha : A ∈ U) (hn : A ≠ 0) : U = ⊤ := by
  have hr (B : Module.End ℂ V) : A ∘ₗ B ∈ U := by
    refine end_induction ρ (P := fun x ↦ A ∘ₗ x ∈ U) ?_ ?_ ?_ B
    · intro p
      have := h A ha p 1
      rw [inv_one,map_one] at this
      exact this
    · intro x y hx hy; rw [comp_add]; exact U.add_mem hx hy
    · intro a x hx; rw [comp_smul]; exact U.smul_mem _ hx
  have hl (B : Module.End ℂ V) (C : Module.End ℂ W) : C ∘ₗ A ∘ₗ B ∈ U := by
    refine end_induction σ (P := fun x ↦ x ∘ₗ A ∘ₗ B ∈ U) ?_ ?_ ?_ C
    · intro q
      have := h _ (hr B) 1 q⁻¹
      rw [inv_inv,map_one] at this
      exact this
    · intro x y hx hy; rw [add_comp]; exact U.add_mem hx hy
    · intro a x hx; rw [smul_comp]; exact U.smul_mem _ hx
  obtain ⟨v,hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext h)
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ hv
  have ht (d : Dual ℂ V) (w : W) : d.smulRight w ∈ U := by
    have he : f.smulRight w ∘ₗ A ∘ₗ d.smulRight v = d.smulRight w := by
      apply LinearMap.ext
      intro x
      simp [hf]
    rw [← he]
    exact hl _ _
  refine eq_top_iff.mpr fun T _ ↦ ?_
  let b := Module.finBasis ℂ V
  have he : ∑ i, (b.coord i).smulRight (T (b i)) = T := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    simpa only [map_sum,map_smul,LinearMap.smulRight_apply,Basis.coord_apply]
      using congrArg T (b.sum_repr x)
  rw [← he]
  exact U.sum_mem fun _ _ ↦ ht _ _

end BMSZ.Counting.Paired
