import CombUnipotent.AC.ReesKernel
import Mathlib.LinearAlgebra.Prod

/-! # Image of the second map from a fibre product
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] P) (g : N →ₗ[R] P)

theorem second_range :
  ((LinearMap.snd R M N).domRestrict (f.coprod (-g)).ker).range = f.range.comap g := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hy
    have hz' : z.1.2 = y := hz
    show g y ∈ f.range
    rw [← hz']
    apply LinearMap.mem_range.mpr
    refine ⟨z.1.1, ?_⟩
    have h0 : f z.1.1 - g z.1.2 = 0 := by
      rw [sub_eq_add_neg]
      exact LinearMap.mem_ker.mp z.2
    exact sub_eq_zero.mp h0
  · intro hy
    have hgy : g y ∈ f.range := hy
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hgy
    apply LinearMap.mem_range.mpr
    refine ⟨⟨(x, y), ?_⟩, ?_⟩
    · apply LinearMap.mem_ker.mpr
      change f x + -g y = 0
      rw [hx, add_neg_cancel]
    · rfl

end BMSZ.AC.Orbit
