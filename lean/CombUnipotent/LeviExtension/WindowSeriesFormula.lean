import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Right composition with g turns hsum into the desired identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (i : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] W)
    (f : Module.End ℂ U) (g : Module.End ℂ V) (k : Module.End ℂ W)

/-- Right composition with g turns hsum into the desired identity. -/
theorem window_series_formula (i : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] W) (g : Module.End ℂ V) (p : V →ₗ[ℂ] U) (s : W →ₗ[ℂ] V) (hsum : i.comp p + s.comp q = LinearMap.id) : g = i.comp (p.comp g) + s.comp (q.comp g) := by
  have h := congrArg (fun T : Module.End ℂ V => T.comp g) hsum
  simpa only [LinearMap.add_comp, LinearMap.id_comp, LinearMap.comp_assoc] using h.symm

end BMSZ.Theory.LeviExtension.CompactBase
