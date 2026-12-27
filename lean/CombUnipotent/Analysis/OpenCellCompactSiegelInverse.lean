import CombUnipotent.Analysis.OpenCellCompactSiegelPreserves

/-! # Every form-preserving block matrix has an inverse -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)

theorem preserving.bijective {D : Datum I U} {f : (U × U) →L[ℝ] (U × U)}
    (h : D.preserving f) : Function.Bijective f := by
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h₁ := h.1 (0,x.1) x
    have h₂ := h.1 x (x.2,0)
    rw [hx] at h₁ h₂
    simp [form] at h₁ h₂
    exact Prod.ext (norm_eq_zero.mp (by nlinarith : ‖x.1‖ = 0))
      (norm_eq_zero.mp (by nlinarith : ‖x.2‖ = 0))
  exact ⟨hi,(LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp hi⟩

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
