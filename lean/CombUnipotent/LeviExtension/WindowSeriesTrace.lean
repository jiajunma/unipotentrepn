import CombUnipotent.LeviExtension.WindowSeriesSplitting
import CombUnipotent.LeviExtension.WindowSeriesInclusion
import CombUnipotent.LeviExtension.WindowSeriesQuotient
import CombUnipotent.LeviExtension.WindowSeriesFormula
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Compatible endomorphisms have trace equal to the sum of the two endpoint traces -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (i : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] W)
    (f : Module.End ℂ U) (g : Module.End ℂ V) (k : Module.End ℂ W)

/-- Compatible endomorphisms have trace equal to the sum of the two endpoint traces. -/
theorem window_series_trace (hi : Function.Injective i) (hq : Function.Surjective q)
    (he : LinearMap.ker q = LinearMap.range i) (hl : g.comp i = i.comp f)
    (hr : q.comp g = k.comp q) :
    LinearMap.trace ℂ V g = LinearMap.trace ℂ U f + LinearMap.trace ℂ W k := by
  obtain ⟨p, s, hp, hs, hsum⟩ := window_series_splitting i q hi hq he
  rw [window_series_formula i q g p s hsum, map_add,
    window_series_inclusion i f g p hp hl,
    window_series_quotient q g k s hs hr]

end BMSZ.Theory.LeviExtension.CompactBase
