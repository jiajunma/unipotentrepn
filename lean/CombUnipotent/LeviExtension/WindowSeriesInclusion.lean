import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Trace invariance under the one-sided inverse -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (i : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] W)
    (f : Module.End ℂ U) (g : Module.End ℂ V) (k : Module.End ℂ W)

/-- Trace invariance under the one-sided inverse. -/
theorem window_series_inclusion (p : V →ₗ[ℂ] U) (hp : p.comp i = LinearMap.id) (hl : g.comp i = i.comp f) : LinearMap.trace ℂ V (i.comp (p.comp g)) = LinearMap.trace ℂ U f := by
  have hcomp : (p.comp g).comp i = f := by
    rw [LinearMap.comp_assoc, hl, ← LinearMap.comp_assoc, hp, LinearMap.id_comp]
  calc
    LinearMap.trace ℂ V (i.comp (p.comp g)) =
        LinearMap.trace ℂ U ((p.comp g).comp i) :=
      (LinearMap.trace_comp_comm' i (p.comp g)).symm
    _ = LinearMap.trace ℂ U f := congrArg (LinearMap.trace ℂ U) hcomp

end BMSZ.Theory.LeviExtension.CompactBase
