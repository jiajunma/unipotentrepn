import CombUnipotent.Analysis.OpenCellCompactCharacterPowers

/-! # Absolute determinant powers including the zero-dimensional case -/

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

def exponent : ℝ := 2 * (Module.finrank ℝ D.rad : ℝ) / (Module.finrank ℝ U : ℝ)

theorem det_rpow (hc : D.Central) (A : D.levi) :
    |(D.change A).det| = |A.val.det| ^ D.exponent := by
  by_cases hn : Module.finrank ℝ U = 0
  · have : Subsingleton U := Module.finrank_zero_iff.mp hn
    have he : (D.change A).toLinearMap = LinearMap.id :=
      LinearMap.ext fun _ ↦ Subtype.ext (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)
    change |LinearMap.det (D.change A).toLinearMap| = _
    rw [he,LinearMap.det_id,abs_one,exponent,hn,Nat.cast_zero,div_zero,Real.rpow_zero]
  apply (pow_left_inj₀ (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _) hn).mp
  have hn' : (Module.finrank ℝ U : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [← Real.rpow_mul_natCast (abs_nonneg _),exponent,div_mul_cancel₀ _ hn',
    ← Nat.cast_ofNat (n := 2),← Nat.cast_mul,Real.rpow_natCast,← abs_pow,← abs_pow,D.power_identity hc]

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
