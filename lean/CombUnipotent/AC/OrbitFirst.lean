import CombUnipotent.AC.ReesKernel
import Mathlib.LinearAlgebra.Prod

/-! # Image of the first map from a fibre product
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] P) (g : N →ₗ[R] P)

theorem first_range :
  ((LinearMap.fst R M N).domRestrict (f.coprod (-g)).ker).range = g.range.comap f := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hx
    rcases z with ⟨p, hp⟩
    change p.1 = x at hz
    have hp' := LinearMap.mem_ker.mp hp
    change f p.1 + -(g p.2) = 0 at hp'
    change f x ∈ g.range
    apply LinearMap.mem_range.mpr
    refine ⟨p.2, ?_⟩
    have hsub : f p.1 - g p.2 = 0 := by
      rw [sub_eq_add_neg]
      exact hp'
    have hfg := sub_eq_zero.mp hsub
    rw [← hz]
    exact hfg.symm
  · intro hx
    have hx' : f x ∈ g.range := hx
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx'
    apply LinearMap.mem_range.mpr
    refine ⟨⟨(x, y), ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker]
      change f x + -(g y) = 0
      rw [← sub_eq_add_neg, sub_eq_zero]
      exact hy.symm
    · rfl

end BMSZ.AC.Orbit
