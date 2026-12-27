import CombUnipotent.Analysis.OpenCellCompactQuadraticSquare

/-! # The complex sign and the positive scalar on determinant-one blocks -/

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
  {M : Type*} [CommMonoid M] (ψ : P →* M)

def absDet : P →* ℝ where
  toFun p := |(S.top p).det|
  map_one' := by
    rw [S.top_one]
    change |LinearMap.det (1: Module.End ℝ U)| = 1
    rw [map_one,abs_one]
  map_mul' p q := by
    rw [S.top_mul]
    change |LinearMap.det ((S.top p).toLinearMap * (S.top q).toLinearMap)| =
      |LinearMap.det (S.top p).toLinearMap| * |LinearMap.det (S.top q).toLinearMap|
    rw [map_mul,abs_mul]

theorem scalar_exact {p : P} (h : S.scalar (ψ.prod S.absDet) (S.A p))
    (hd : |(S.top p).det| = 1) : ∃ q, S.A q = S.A p ∧ ψ q = 1 := by
  obtain ⟨q,c,hc,hq,hA⟩ := h
  refine ⟨q,?_,congrArg Prod.fst hq⟩
  rcases subsingleton_or_nontrivial U with hU | hU
  · exact Subtype.ext (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)
  · have hq' : |(S.top q).det| = 1 := congrArg Prod.snd hq
    have ht : S.top p = c • S.top q := congrArg Subtype.val hA
    rw [ht] at hd
    change |LinearMap.det (c • (S.top q).toLinearMap)| = 1 at hd
    rw [LinearMap.det_smul,abs_mul,abs_of_pos (pow_pos hc _)] at hd
    change |LinearMap.det (S.top q).toLinearMap| = 1 at hq'
    rw [hq',mul_one,pow_eq_one_iff_of_nonneg hc.le (Module.finrank_pos (R := ℝ) (M := U)).ne'] at hd
    rw [hA,hd,one_smul]

theorem A_same {p q : P} (h : S.A q = S.A p) : S.A (p*q⁻¹) = D.eye := by
  rw [S.A_mul,← h,← S.A_mul,mul_inv_cancel,S.A_one]
end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
