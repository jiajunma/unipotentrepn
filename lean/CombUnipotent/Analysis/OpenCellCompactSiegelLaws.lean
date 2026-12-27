import CombUnipotent.Analysis.OpenCellCompactSiegelExtract

/-! # The semidirect product laws of the Siegel coordinates -/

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

theorem off_mul (p q : P) :
    S.off (p*q) = S.top p * S.off q + S.off p * S.low q := by
  apply ContinuousLinearMap.ext
  intro x
  have h := S.second (p*q) x
  rw [map_mul,mul_def,comp_apply,S.second q,S.pair p] at h
  exact (Prod.mk.inj h.symm).1

theorem shear_mul (p q : P) :
    S.Y (p*q) = S.Y p + D.change (S.A p) (S.Y q) := by
  apply Subtype.ext
  rw [Submodule.coe_add,change_val]
  change S.off (p*q) * adjoint (S.top (p*q)) = S.off p * adjoint (S.top p) +
    S.top p * (S.off q * adjoint (S.top q)) * adjoint (S.top p)
  rw [S.off_mul,S.top_mul,adj_mul,add_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (S.low q),S.low_adj,one_mul]
  exact add_comm _ _

def left : P →* (D.levi →L[ℝ] D.levi) where
  toFun p := D.left (S.A p)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change S.top 1*x.val = x.val
    rw [S.top_one,one_mul]
  map_mul' p q := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change S.top (p*q)*x.val = S.top p*(S.top q*x.val)
    rw [S.top_mul,mul_assoc]

def change : P →* (D.rad →L[ℝ] D.rad) where
  toFun p := D.change (S.A p)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change S.top 1*x.val*adjoint (S.top 1) = x.val
    rw [S.top_one,adjoint_one,one_mul,mul_one]
  map_mul' p q := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change S.top (p*q)*x.val*adjoint (S.top (p*q)) =
      S.top p*(S.top q*x.val*adjoint (S.top q))*adjoint (S.top p)
    simp only [S.top_mul,adj_mul,mul_assoc]

theorem top_det (p : P) : (S.top p).det ≠ 0 :=
  ParabolicScale.det_ne
    (show P →* (U →L[ℝ] U) from ⟨⟨S.top,S.top_one⟩,S.top_mul⟩) p

end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
