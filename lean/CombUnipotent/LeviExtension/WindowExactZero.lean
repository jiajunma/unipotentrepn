import CombUnipotent.LeviExtension.WindowExactInclusion
import CombUnipotent.LeviExtension.WindowSeriesKernel
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The window term vanishes by exactness -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {U V E F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (b : E →ₗ[ℂ] U) (p : U →ₗ[ℂ] E) (c : F →ₗ[ℂ] V) (r : V →ₗ[ℂ] F)
    (i : U →ₗ[ℂ] V)
    {W J : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup J] [Module ℂ J]
    (d : J →ₗ[ℂ] W) (s : W →ₗ[ℂ] J) (q : V →ₗ[ℂ] W)

/-- The window term vanishes by exactness. -/
theorem window_exact_zero
    (hb : ∀ x : E, p (b x) = x)
    (hi : ∀ x : U, i (b (p x)) = c (r (i x)))
    (he : LinearMap.ker q = LinearMap.range i) :
    ∀ x : E, s (q (c (r (i (b x))))) = 0 := by
  intro x
  have h1 : c (r (i (b x))) = i (b x) := by
    have h := hi (b x)
    rw [hb x] at h
    exact h.symm
  have h2 : q (i (b x)) = 0 := by
    have hmem : i (b x) ∈ LinearMap.range i := ⟨b x, rfl⟩
    rw [← he] at hmem
    simpa using hmem
  rw [h1, h2, map_zero]

end BMSZ.Theory.LeviExtension.CompactBase
