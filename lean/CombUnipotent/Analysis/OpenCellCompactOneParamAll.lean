import CombUnipotent.Analysis.OpenCellCompactOneParamAutomatic

/-! # Products in the full set of continuous one-parameter subgroups -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace OneParam
open Cayley ContinuousLinearMap NormedSpace
variable {W I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (F : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (a : I → W →ₗ[ℝ] W)
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  (T : G →* (W →L[ℝ] W)) (V : Submodule ℝ (W →L[ℝ] W))
  (hc : IsClosedMap T) (hk : {g | T g = 1}.Finite)
  (he : ∀ X ∈ V, ∀ t : ℝ, exp (t • X) ∈ Set.range T)

omit [IsTopologicalGroup G] [T1Space G] in
theorem all (hT : Continuous T) : directions T = {d | Direction d} := by
  have := FiniteDimensional.completeSpace ℝ W
  ext d
  refine ⟨fun h ↦ h.1,fun h ↦ ⟨h,?_⟩⟩
  change Direction d at h
  exact exponential (T ∘ d) (hT.comp h.cont) (by rw [Function.comp_apply,h.zero,map_one])
    (by intro x y; rw [Function.comp_apply,h.add,map_mul]; rfl)

omit [IsTopologicalGroup G] [T1Space G] in
theorem smooth (hT : Continuous T) {d} (hd : Direction d) : ContDiff ℝ ∞ (T ∘ d) :=
  matrix_smooth T (by rw [all T hT]; exact hd)

include hk he in
theorem full_chart (hT : IsProperMap T) (hr : ∀ᶠ g in 𝓝 (1:G), read (T g) ∈ V) :
    ∃ u : V → G, Extension.Product {d | Direction d} u ∧ Nonempty (Extension.MatrixFrame T u) := by
  rw [← all T hT.continuous]
  exact frame T V hk he hT hr

theorem exp_bijective (X : W →L[ℝ] W) : Function.Bijective ⇑(NormedSpace.exp X) := by
  have := FiniteDimensional.completeSpace ℝ W
  exact ContinuousLinearMap.isUnit_iff_bijective.mp (isUnit_exp_of_mem_ball
    ((expSeries_radius_eq_top ℝ (W →L[ℝ] W)).symm ▸ edist_lt_top _ _))
end OneParam
end Compact
end BMSZ.Analysis.OpenCell
