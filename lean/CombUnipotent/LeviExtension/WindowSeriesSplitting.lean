import CombUnipotent.LeviExtension.WindowSeriesSection
import CombUnipotent.LeviExtension.WindowSeriesSum
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Construct a left inverse by correcting an arbitrary left inverse -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (i : U →ₗ[ℂ] V) (q : V →ₗ[ℂ] W)

/-- Construct a left inverse by correcting an arbitrary left inverse. -/
theorem window_series_splitting (hi : Function.Injective i) (hq : Function.Surjective q) (he : LinearMap.ker q = LinearMap.range i) : ∃ (r : V →ₗ[ℂ] U) (s : W →ₗ[ℂ] V), r.comp i = LinearMap.id ∧ q.comp s = LinearMap.id ∧ i.comp r + s.comp q = LinearMap.id := by
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  refine ⟨p.comp (LinearMap.id - s.comp q), s, ?_, hs, ?_⟩
  · exact window_series_section (i := i) (q := q) (p := p) (s := s) (hp := hp) (he := he)
  · exact window_series_sum (i := i) (q := q) (p := p) (s := s) (hp := hp) (hs := hs) (he := he)

end BMSZ.Theory.LeviExtension.CompactBase
