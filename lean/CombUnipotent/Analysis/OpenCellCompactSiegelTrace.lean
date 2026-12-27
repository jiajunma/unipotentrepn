import CombUnipotent.Analysis.OpenCellCompactScaleBlockModulus

/-! # Equality of left and right multiplication determinants on a transpose-closed algebra -/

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
local notation "Mat" => (U →L[ℝ] U)

theorem adj_mul (A B : Mat) : adjoint (A*B) = adjoint B * adjoint A := adjoint_comp A B

variable (L : Submodule ℝ (U →L[ℝ] U))

def tracePair : L →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
  let e := Module.finBasis ℝ U
  LinearMap.mk₂ ℝ (fun X Y : L ↦ ∑ i, ⟪adjoint X.val (e i),Y.val (e i)⟫_ℝ)
    (by intro x y z; simp [inner_add_left,Finset.sum_add_distrib])
    (by intro c x y; simp [real_inner_smul_left,Finset.mul_sum])
    (by intro x y z; simp [inner_add_right,Finset.sum_add_distrib])
    (by intro c x y; simp [real_inner_smul_right,Finset.mul_sum])

variable (hl : ∀ A ∈ L, adjoint A ∈ L)
include hl

theorem trace_bijective : Function.Bijective (tracePair L) := by
  let e := Module.finBasis ℝ U
  have hi : Function.Injective (tracePair L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    let y : L := ⟨adjoint x.val,hl _ x.prop⟩
    have he : ∑ i, ⟪adjoint x.val (e i),adjoint x.val (e i)⟫_ℝ = 0 :=
      LinearMap.congr_fun hx y
    have hb : (adjoint x.val).toLinearMap = 0 := by
      apply e.ext
      intro i
      exact (inner_self_eq_zero (𝕜 := ℝ)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ real_inner_self_nonneg)).mp he i
          (Finset.mem_univ _))
    have h0 : adjoint x.val = 0 := ContinuousLinearMap.ext (fun z ↦ LinearMap.congr_fun hb z)
    exact Subtype.ext (adjoint.injective (h0.trans (map_zero adjoint).symm))
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_linearMap ℝ ℝ L ℝ,Module.finrank_self,mul_one])).mp hi⟩

theorem balanced (A : Mat) (l r : L →L[ℝ] L)
    (h₁ : ∀ x, (l x).val = A*x.val) (h₂ : ∀ x, (r x).val = x.val*A) :
    r.det = l.det := by
  let F := LinearEquiv.ofBijective (tracePair L) (trace_bijective L hl)
  have he : F.toLinearMap.comp (r.toLinearMap.comp F.symm.toLinearMap) =
      l.toLinearMap.dualMap := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := F.surjective v
    apply LinearMap.ext
    intro y
    change F (r (F.symm (F x))) y = F x (l y)
    rw [LinearEquiv.symm_apply_apply]
    change tracePair L (r x) y = tracePair L x (l y)
    simp only [tracePair,LinearMap.mk₂_apply,h₂,h₁,mul_def,comp_apply,
      adjoint_inner_left]
  have hh := congrArg LinearMap.det he
  rw [LinearMap.det_conj,LinearMap.det_dualMap] at hh
  exact hh

end Siegel
end Compact
end BMSZ.Analysis.OpenCell
