import CombUnipotent.LeviExtension.WindowSeriesProjection
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The window sum is the identity on V -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (i : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] W)

/-- The window sum is the identity on V. -/
theorem window_series_sum (p : V →ₗ[ℂ] U) (s : W →ₗ[ℂ] V) (hp : p.comp i = LinearMap.id) (hs : q.comp s = LinearMap.id) (he : LinearMap.ker q = LinearMap.range i) : i.comp (p.comp (LinearMap.id - s.comp q)) + s.comp q = LinearMap.id := by
  apply LinearMap.ext
  intro v
  have hqv : q (s (q v)) = q v := by
    have h := congrArg (fun f : W →ₗ[ℂ] W => f (q v)) hs
    simpa using h
  have hmem : v - s (q v) ∈ LinearMap.ker q := by
    change q (v - s (q v)) = 0
    rw [map_sub, hqv, sub_self]
  rw [he] at hmem
  obtain ⟨u, hu⟩ := hmem
  have hpi : p (i u) = u := by
    have h := congrArg (fun f : U →ₗ[ℂ] U => f u) hp
    simpa using h
  have hip : i (p (v - s (q v))) = v - s (q v) := by
    rw [← hu, hpi]
  change i (p (v - s (q v))) + s (q v) = v
  rw [hip]
  exact sub_add_cancel _ _

end BMSZ.Theory.LeviExtension.CompactBase
