import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import CombUnipotent.Analysis.OpenCellCompactQuadraticConnected

/-! # Invertible complex pencils have finite exceptional sets -/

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
open scoped ComplexConjugate
variable {D} {V : Type*} [AddCommGroup V] [Module ℂ V]

def regular (F : Module.End ℂ V) :=
  {z : ℂ | IsUnit (1 - z • F) ∧ IsUnit (1 - conj z • F)}

theorem bad_finite [FiniteDimensional ℂ V] (F : Module.End ℂ V) :
    (regular F)ᶜ.Finite := by
  let S := ((fun z : ℂ ↦ z⁻¹) '' spectrum ℂ F)
  have hs : S.Finite := (Module.End.finite_spectrum F).image _
  have hbad (z : ℂ) (hz : ¬ IsUnit (1-z • F)) : z ∈ S := by
    have hn : z ≠ 0 := by rintro rfl; simp at hz
    refine ⟨z⁻¹,spectrum.mem_iff.mpr (fun h ↦ hz ?_),inv_inv z⟩
    have h₁ := ((isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ (Module.End ℂ V))).mul h
    rwa [mul_sub,← map_mul,mul_inv_cancel₀ hn,map_one,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul] at h₁
  refine (hs.union (hs.image (starRingEnd ℂ))).subset ?_
  intro z hz
  change ¬(IsUnit (1-z • F) ∧ IsUnit (1-conj z • F)) at hz
  rcases not_and_or.mp hz with h | h
  · exact Or.inl (hbad _ h)
  · exact Or.inr ⟨_,hbad _ h,starRingEnd_self_apply _⟩

theorem regular_connected [FiniteDimensional ℂ V] (F : Module.End ℂ V) :
    PreconnectedSpace (regular F) := by
  have h := Set.Countable.isConnected_compl_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num)
    (bad_finite F).countable
  rw [compl_compl] at h
  exact isPreconnected_iff_preconnectedSpace.mp h.isPreconnected

def detour (X : D.levi) (z : ℂ) : D.levi :=
  D.eye - (2*z.re) • X + Complex.normSq z • D.left X X

theorem detour_zero (X : D.levi) : detour X 0 = D.eye := by simp [detour]

theorem detour_one (A : D.levi) : detour (D.eye - A) 1 = D.left A A := by
  simp only [detour,Complex.one_re,mul_one,Complex.normSq_one,one_smul,two_smul]
  apply Subtype.ext
  change 1 - ((1 - A.val) + (1 - A.val)) + (1 - A.val)*(1 - A.val) = A.val*A.val
  rw [sub_mul,one_mul,mul_sub,mul_one]
  abel

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
