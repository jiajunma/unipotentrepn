import CombUnipotent.Analysis.OpenCellCompactQuadraticIncrease

/-! # Path connectedness of the real symplectic matrix group -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Symplectic
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (F : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
  (ha : ∀ x, F x x = 0) (hn : ∀ x, (∀ y, F x y = 0) → x = 0)

include ha hn in
theorem to_one (A : W →L[ℝ] W) (h : A ∈ matrices F) : JoinedIn (matrices F) A 1 := by
  by_cases hA : ∀ x, A x = x
  · have h1 : A = 1 := ContinuousLinearMap.ext hA
    rw [h1]
    exact JoinedIn.refl (one_mem F)
  push Not at hA
  obtain ⟨x,hx⟩ := hA
  obtain ⟨B,hB,hAB,hj⟩ := increase F ha hn h hx
  exact hj.trans (to_one B hB)
termination_by Module.finrank ℝ W - Module.finrank ℝ (fixed A)
decreasing_by
  have h₁ := Submodule.finrank_lt_finrank_of_lt hAB
  have h₂ := (fixed B).finrank_le
  omega

include ha hn in
theorem connected : IsPathConnected (matrices F) := by
  exact ⟨1,one_mem F,fun A hA ↦ (to_one F ha hn A hA).symm⟩

include ha hn in
theorem connected_image {G : Type*} {U : Type*} [TopologicalSpace U]
    (A : G → U) (e : (W →L[ℝ] W) → U) (he : Continuous e)
    (him : Set.range A = e '' matrices F) : IsPreconnected (Set.range A) := by
  rw [him]
  exact ((connected F ha hn).image he).isConnected.isPreconnected
end Symplectic
end Compact
end BMSZ.Analysis.OpenCell
