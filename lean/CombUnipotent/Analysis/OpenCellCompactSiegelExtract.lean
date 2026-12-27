import CombUnipotent.Analysis.OpenCellCompactSiegelParabolic

/-! # Recovering the Levi and vector columns of a Siegel element -/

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
namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)

theorem adj_inv (p : P) : adjoint (S.top p) * adjoint (S.top p⁻¹) = 1 := by
  rw [← adj_mul,← S.top_mul,inv_mul_cancel,S.top_one,adjoint_one]

theorem adj_low (p : P) : adjoint (S.top p) * S.low p = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [mul_def,comp_apply,adjoint_inner_right]
  have h := (S.preserves p).1 (0,x) (y,0)
  rw [S.second,S.first] at h
  simpa [form] using h

theorem low_eq (p : P) : S.low p = adjoint (S.top p⁻¹) := by
  have h := S.adj_inv p⁻¹
  rw [inv_inv] at h
  calc
    _ = adjoint (S.top p⁻¹) * adjoint (S.top p) * S.low p := by rw [h,one_mul]
    _ = _ := by rw [mul_assoc,S.adj_low,mul_one]

theorem low_adj (p : P) : S.low p * adjoint (S.top p) = 1 := by
  rw [S.low_eq,← adj_mul,← S.top_mul,mul_inv_cancel,S.top_one,adjoint_one]

theorem low_adj_apply (p : P) (x : U) : S.low p (adjoint (S.top p) x) = x :=
  DFunLike.congr_fun (S.low_adj p) x

theorem off_commute (p : P) (i) : S.off p * D.dual i = D.a i * S.off p := by
  apply ContinuousLinearMap.ext
  intro x
  have h := (S.preserves p).2.1 i (0,x)
  rw [S.second,extra,extra,map_zero,S.second] at h
  exact congrArg Prod.fst h

theorem shear_mem (p : P) : S.off p * adjoint (S.top p) ∈ D.rad := by
  constructor
  · intro i
    rw [mul_assoc,D.comm_dual _ (S.top_mem p),← mul_assoc,S.off_commute,mul_assoc]
  · intro x y
    have h := (S.preserves p).1 (0,adjoint (S.top p) x) (0,adjoint (S.top p) y)
    rw [S.second,S.second,S.low_adj_apply,S.low_adj_apply] at h
    simpa only [form,inner_zero_left,inner_zero_right,mul_zero,add_zero,mul_def,comp_apply] using h

def A (p : P) : D.levi := ⟨_,S.top_mem p⟩
def Y (p : P) : D.rad := ⟨_,S.shear_mem p⟩
def coord (p : P) := (S.A p,S.Y p)

theorem coord_cont : Continuous S.coord := by
  have h : Continuous (fun p ↦ S.off p * adjoint (S.top p)) :=
    S.off_continuous.mul (adjoint.continuous.comp S.top_continuous)
  exact (S.top_continuous.subtype_mk S.top_mem).prodMk (h.subtype_mk S.shear_mem)

theorem off_eq (p : P) : S.off p = (S.Y p).val*S.low p := by
  change _ = (S.off p*adjoint (S.top p))*S.low p
  rw [mul_assoc,S.adj_low,mul_one]

end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
