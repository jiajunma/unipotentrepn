import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Cyclicity and the splitting reduce the trace to k -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (i : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] W)
    (f : Module.End ℂ U) (g : Module.End ℂ V) (k : Module.End ℂ W)

/-- Cyclicity and the splitting reduce the trace to k. -/
theorem window_series_quotient (s : W →ₗ[ℂ] V) (hs : q.comp s = LinearMap.id) (hr : q.comp g = k.comp q) :
    LinearMap.trace ℂ V (s.comp (q.comp g)) = LinearMap.trace ℂ W k := by
  have hcomp : (k.comp q).comp s = k := by
    apply LinearMap.ext
    intro w
    have hw := congrArg (fun l : W →ₗ[ℂ] W => l w) hs
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hw
    change k (q (s w)) = k w
    rw [hw]
  rw [LinearMap.trace_comp_comm' (q.comp g) s, hr, hcomp]

end BMSZ.Theory.LeviExtension.CompactBase
