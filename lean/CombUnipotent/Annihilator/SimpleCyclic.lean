import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Group.Subgroup.Lattice

/-! # Nonzero vectors generate a simple representation
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

theorem simple_cyclic {U : Type*} [Ring U] [Algebra ℂ U] {V : Type*} [AddCommGroup V] [Module ℂ V] (d : U →ₐ[ℂ] End ℂ V) (s : ∀ W : Submodule ℂ V, (∀ u, ∀ v ∈ W, d u v ∈ W) → W = ⊥ ∨ W = ⊤) (v : V) (hv : v ≠ 0) :
  ∀ x : V, ∃ u : U, d u v = x := by
  intro x
  let e : U →ₗ[ℂ] V :=
    { toFun := fun u => d u v
      map_add' := by
        intro a b
        simp [map_add, LinearMap.add_apply]
      map_smul' := by
        intro c a
        simp [map_smul, LinearMap.smul_apply] }
  have hstable : ∀ u, ∀ y ∈ LinearMap.range e, d u y ∈ LinearMap.range e := by
    intro u y hy
    rcases hy with ⟨t, rfl⟩
    refine ⟨u * t, ?_⟩
    change d (u * t) v = d u (d t v)
    simp only [map_mul, Module.End.mul_apply]
  rcases s (LinearMap.range e) hstable with hbot | htop
  · have he : e 1 = 0 := by
      have hmem : e 1 ∈ LinearMap.range e := ⟨1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    have he1 : e 1 = v := by
      change d (1 : U) v = v
      simp
    exact (hv (he1.symm.trans he)).elim
  · have hx : x ∈ LinearMap.range e := by
      rw [htop]
      simp
    rcases hx with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change d u v = x
    exact hu

end BMSZ.Counting.Continuation.AV.StringOperator
