import CombUnipotent.LeviExtension.WindowExactInclusion
import CombUnipotent.LeviExtension.WindowExactProjection
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The kernel-range condition gives an exact preimage for the compressed map -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {U V E F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (b : E →ₗ[ℂ] U) (p : U →ₗ[ℂ] E) (c : F →ₗ[ℂ] V) (r : V →ₗ[ℂ] F)
    (i : U →ₗ[ℂ] V)
    {W J : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup J] [Module ℂ J]
    (d : J →ₗ[ℂ] W) (s : W →ₗ[ℂ] J) (q : V →ₗ[ℂ] W)

/-- The kernel-range condition gives an exact preimage for the compressed map. -/
theorem window_exact_range (hc : ∀ x : F, r (c x) = x) (hi : ∀ x : U, i (b (p x)) = c (r (i x))) (hq : ∀ x : V, q (c (r x)) = d (s (q x))) (he : LinearMap.ker q = LinearMap.range i) : ∀ y : F, s (q (c y)) = 0 → ∃ x : E, r (i (b x)) = y := by
  intro y hy
  have hcr : c (r (c y)) = c y := congrArg c (hc y)
  have hqcy := hq (c y)
  rw [hcr] at hqcy
  have hq0 : q (c y) = 0 := by
    rw [hqcy, hy, map_zero]
  have hmem : c y ∈ LinearMap.ker q := by
    rw [LinearMap.mem_ker]
    exact hq0
  rw [he] at hmem
  rcases hmem with ⟨u, hu⟩
  refine ⟨p u, ?_⟩
  calc
    r (i (b (p u))) = r (c (r (i u))) := by rw [hi u]
    _ = r (i u) := hc (r (i u))
    _ = r (c y) := by rw [hu]
    _ = y := hc y

end BMSZ.Theory.LeviExtension.CompactBase
