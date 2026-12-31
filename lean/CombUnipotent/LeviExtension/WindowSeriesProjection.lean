import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The corrected vector lies in the image of i by exactness and the right-inverse identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (i : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] W)

/-- The corrected vector lies in the image of i by exactness and the right-inverse identity. -/
theorem window_series_projection (s : W →ₗ[ℂ] V) (hs : q.comp s = LinearMap.id)
    (he : LinearMap.ker q = LinearMap.range i) (v : V) :
    ∃ u : U, i u = v - s (q v) := by
  have hy : q (v - s (q v)) = 0 := by
    have h : q (s (q v)) = q v := by
      simpa using DFunLike.congr_fun hs (q v)
    rw [map_sub, h, sub_self]
  have hmem : v - s (q v) ∈ LinearMap.range i := by
    rw [← he, LinearMap.mem_ker]
    exact hy
  rcases hmem with ⟨u, hu⟩
  exact ⟨u, hu⟩

end BMSZ.Theory.LeviExtension.CompactBase
