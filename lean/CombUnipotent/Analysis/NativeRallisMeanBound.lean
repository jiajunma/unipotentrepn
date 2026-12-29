import CombUnipotent.Analysis.NativeRallisMean

/-! # The exponent of Lemma 6.7, including the zero space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit RootDensity BMSZ.Analysis.Positive
open MeasureTheory QuotientDual Topology
open OpenCell OpenCell.Compact OpenCell.Compact.Wallach OpenCell.Induction
open BMSZ.Analysis.Polar.Lie
open scoped Classical ENNReal
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace SplitPlane
open NativePlane
variable {R : ClassicalGroup} (D : SiegelSeed.Frame R.space)
open Cutoff RadialPolynomial

theorem mean_bounded (R : ClassicalGroup) (ν : ℝ) (hm : maximal R) :
    IsBounded R.sig.kind.mult (exponent R.sig.kind R.sig.dim ν)
      R.native.profile (averageMajorant R ν) := by
  apply (isBounded_iff (μ := exponent R.sig.kind R.sig.dim ν)
    (positive_multiplicity R.sig).le R.native.hc).mpr
  change ExpBound (growthRate R ν) (averageMajorant R ν)
  by_cases hn : 0 < R.sig.dim
  · obtain ⟨c,n,hc,h⟩ := mean_growth R ν hm hn
    refine ⟨c,n,hc,fun t ↦ ?_⟩
    by_cases ht : t ∈ Polar.ordered R.sig
    · exact h t ht
    simp only [averageMajorant,ht,ite_false]
    exact mul_nonneg (mul_nonneg hc.le (poly_nonneg _ _)) (Real.exp_pos _).le
  have hr : R.sig.rank = 0 := by
    unfold maximal at hm
    have hc : 0 < R.sig.copies := by
      unfold Signature.copies
      cases R.sig.kind <;> norm_num
    by_contra h
    have hp : 0 < 2 * R.sig.copies * R.sig.rank := by positivity
    omega
  let t := R.native.coord 1
  have h₁ := average_pos ν (1 : R.G)
  have h₂ := Real.exp_pos (growthRate R ν t)
  refine ⟨averageMajorant R ν t / Real.exp (growthRate R ν t),0,div_pos h₁ h₂,fun x ↦ ?_⟩
  have he : x = t := by
    funext i
    exact (show False by have := i.isLt; omega).elim
  rw [he,poly,pow_zero,mul_one,div_mul_cancel₀ _ h₂.ne']

end SplitPlane
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
