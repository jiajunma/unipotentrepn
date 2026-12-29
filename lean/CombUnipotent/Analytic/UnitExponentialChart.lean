import CombUnipotent.Analytic.UnitModel

/-! # A local chart and uniqueness for exponential lines in the group of units -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_exp_chart {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] :
    ∃ U ∈ 𝓝 (0 : R), Set.InjOn unitExp U := by
  have h : HasStrictFDerivAt (NormedSpace.exp : R → R)
      (↑(ContinuousLinearEquiv.refl ℂ R) : R →L[ℂ] R) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℂ)
  let e := h.toOpenPartialHomeomorph NormedSpace.exp
  refine ⟨e.source, e.open_source.mem_nhds ?_, ?_⟩
  · exact h.mem_toOpenPartialHomeomorph_source
  · intro x hx y hy hxy
    exact e.injOn hx hy (congrArg Units.val hxy)

theorem unit_exp_line_unique {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {x y : R} (h : ∀ᶠ t : ℂ in 𝓝 0, unitExp (t • x) = unitExp (t • y)) :
    x = y := by
  have hstrict : HasStrictFDerivAt (NormedSpace.exp : R → R)
      (↑(ContinuousLinearEquiv.refl ℂ R) : R →L[ℂ] R) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℂ)
  let e := hstrict.toOpenPartialHomeomorph NormedSpace.exp
  have he : ∀ᶠ z in 𝓝 (0 : R), z ∈ e.source :=
    e.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source
  have hline (z : R) : ∀ᶠ t : ℂ in 𝓝 0, t • z ∈ e.source := by
    have hc : Continuous (fun t : ℂ => t • z) :=
      continuous_id.smul continuous_const
    have ht := hc.tendsto (0 : ℂ)
    simp only [zero_smul] at ht
    exact ht.eventually he
  have hn : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ≠ 0 :=
    self_mem_nhdsWithin
  obtain ⟨t, ht, hxy, hx, hy⟩ :=
    (hn.and ((h.and ((hline x).and (hline y))).filter_mono
      nhdsWithin_le_nhds)).exists
  exact smul_right_injective R ht (e.injOn hx hy (congrArg Units.val hxy))

theorem unit_exp_is_preconnected {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] :
    IsPreconnected (Set.range (unitExp : R → Rˣ)) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  have h : Continuous (unitExp : R → Rˣ) := by
    apply Units.continuous_iff.mpr
    constructor
    · exact NormedSpace.exp_continuous
    · exact NormedSpace.exp_continuous.comp continuous_neg
  exact isPreconnected_range h

end BMSZ.Counting.Analytic
