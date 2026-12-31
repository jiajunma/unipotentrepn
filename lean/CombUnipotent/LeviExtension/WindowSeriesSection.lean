import CombUnipotent.LeviExtension.WindowSeriesKernel
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The section composite is the identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (i : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] W)

/-- The section composite is the identity. -/
theorem window_series_section
    (p : V →ₗ[ℂ] U) (s : W →ₗ[ℂ] V)
    (hp : p.comp i = LinearMap.id)
    (he : LinearMap.ker q = LinearMap.range i) :
    (p.comp (LinearMap.id - s.comp q)).comp i = LinearMap.id := by
  apply LinearMap.ext
  intro u
  have hqu : q (i u) = 0 := window_series_kernel (i := i) (q := q) he u
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hqu, map_zero, sub_zero]
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using DFunLike.congr_fun hp u

end BMSZ.Theory.LeviExtension.CompactBase
