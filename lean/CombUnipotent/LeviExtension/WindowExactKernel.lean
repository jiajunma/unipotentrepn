import CombUnipotent.LeviExtension.WindowExactRange
import CombUnipotent.LeviExtension.WindowExactZero
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The compressed kernel equals the compressed range -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {U V E F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (b : E →ₗ[ℂ] U) (p : U →ₗ[ℂ] E) (c : F →ₗ[ℂ] V) (r : V →ₗ[ℂ] F)
    (i : U →ₗ[ℂ] V)
    {W J : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup J] [Module ℂ J]
    (d : J →ₗ[ℂ] W) (s : W →ₗ[ℂ] J) (q : V →ₗ[ℂ] W)

/-- The compressed kernel equals the compressed range. -/
theorem window_exact_kernel
    (hb : ∀ x : E, p (b x) = x)
    (hc : ∀ x : F, r (c x) = x)
    (hi : ∀ x : U, i (b (p x)) = c (r (i x)))
    (hq : ∀ x : V, q (c (r x)) = d (s (q x)))
    (he : LinearMap.ker q = LinearMap.range i) :
    LinearMap.ker (s.comp (q.comp c)) = LinearMap.range (r.comp (i.comp b)) := by
  have hqi : ∀ u : U, q (i u) = 0 := by
    intro u
    apply LinearMap.mem_ker.mp
    rw [he]
    exact LinearMap.mem_range.mpr ⟨u, rfl⟩
  apply Submodule.ext
  intro y
  constructor
  · intro hy
    have hAy : (s.comp (q.comp c)) y = 0 := LinearMap.mem_ker.mp hy
    have hA : s (q (c y)) = 0 := by
      simpa only [LinearMap.comp_apply] using hAy
    have hcy : q (c y) = 0 := by
      have h := hq (c y)
      rw [hc y] at h
      rw [hA, map_zero] at h
      exact h
    have hcyker : c y ∈ LinearMap.ker q := LinearMap.mem_ker.mpr hcy
    have hcyrange : c y ∈ LinearMap.range i := by
      rw [← he]
      exact hcyker
    rcases LinearMap.mem_range.mp hcyrange with ⟨u, hu⟩
    have hriu : r (i u) = y := by
      rw [hu, hc y]
    apply LinearMap.mem_range.mpr
    refine ⟨p u, ?_⟩
    change r (i (b (p u))) = y
    calc
      r (i (b (p u))) = r (c (r (i u))) := by rw [hi u]
      _ = r (c y) := by rw [hriu]
      _ = y := hc y
  · intro hy
    rcases LinearMap.mem_range.mp hy with ⟨x, hx⟩
    have hBx : r (i (b x)) = y := by
      simpa only [LinearMap.comp_apply] using hx
    apply LinearMap.mem_ker.mpr
    change s (q (c y)) = 0
    rw [← hBx]
    have hcx : c (r (i (b x))) = i (b x) := by
      have h := hi (b x)
      rw [hb x] at h
      exact h.symm
    rw [hcx, hqi (b x), map_zero]

end BMSZ.Theory.LeviExtension.CompactBase
