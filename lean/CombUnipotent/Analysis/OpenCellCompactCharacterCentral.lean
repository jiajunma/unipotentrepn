import CombUnipotent.Analysis.OpenCellCompactCharacterPair

/-! # A cyclic linear functional is determined by its value at the identity -/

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

theorem trace_test (X : (U →L[ℝ] U)) (h : tr (X*adjoint X) = 0) : X = 0 := by
  rw [tr_cycle,tr_nonneg] at h
  let e := stdOrthonormalBasis ℝ U
  have he : X.toLinearMap = 0 := by
    apply e.toBasis.ext
    intro i
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h i
      (Finset.mem_univ _)
    change X (e i) = 0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  exact ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun he x

theorem traces_bijective : Function.Bijective D.traces := by
  have hi : Function.Injective D.traces := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    let y : D.levi := ⟨adjoint x.val,D.stable _ x.prop⟩
    exact Subtype.ext (trace_test x.val (LinearMap.congr_fun hx y))
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_linearMap ℝ ℝ D.levi ℝ,Module.finrank_self,mul_one])).mp hi⟩

theorem cyclic_zero (h : D.Central) (F : D.levi →ₗ[ℝ] ℝ)
    (h₁ : F D.eye = 0) (hc : ∀ A X, F (D.left A X) = F (D.right A X)) : F = 0 := by
  obtain ⟨Z,rfl⟩ := D.traces_bijective.2 F
  have hz (A : D.levi) : D.left Z A = D.right Z A := by
    apply D.traces_bijective.1
    apply LinearMap.ext
    intro X
    change tr (Z.val*A.val*X.val) = tr (A.val*Z.val*X.val)
    rw [mul_assoc,mul_assoc,tr_cycle A.val,mul_assoc]
    exact hc A X
  obtain ⟨c,rfl⟩ := h Z hz
  have he : adjoint (c • D.eye.val) = (c • D.eye.val) := by
    change adjoint (c • (1:(U →L[ℝ] U))) = c • (1:(U →L[ℝ] U))
    rw [map_smul,adjoint_one]
  have hx : D.traces (c • D.eye) (c • D.eye) = 0 := by rw [map_smul,h₁,smul_zero]
  have h0 : c • D.eye = 0 := by
    apply Subtype.ext
    apply trace_test
    rw [Submodule.coe_smul_of_tower,he]
    exact hx
  rw [h0,map_zero]

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
