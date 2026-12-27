import CombUnipotent.Analysis.OpenCellCompactCayleyAxis

/-! # A continuous determinant parameter for the character -/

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
  (ψ : P →* ℂ) (hk : ∀ g, S.T g = 1 → ψ g = 1)

def radius (p : P) := Real.log (S.absDet p) / Module.finrank ℝ U

theorem radius_one : S.radius 1 = 0 := by simp [radius]

theorem radius_cont : Continuous S.radius := by
  apply Continuous.div_const
  apply Continuous.log _ (fun p ↦ (abs_pos.mpr (S.top_det p)).ne')
  exact (continuous_det.comp S.top_continuous).abs

theorem abs_axis (t : ℝ) :
    S.absDet (S.axis t) = Real.exp (Module.finrank ℝ U * t) := by
  have ht : S.top (S.axis t) = Real.exp t • (1:(U →L[ℝ] U)) := congrArg Subtype.val (S.axis_spec t)
  change |(S.top _).det| = _
  rw [ht]
  change |LinearMap.det (Real.exp t • (1:Module.End ℝ U))| = _
  rw [LinearMap.det_smul,map_one,mul_one,abs_of_pos (pow_pos (Real.exp_pos t) _),Real.exp_natCast_mul]

theorem abs_radius (p : P) : S.absDet (S.axis (S.radius p)) = S.absDet p := by
  rcases subsingleton_or_nontrivial U with h | h
  · have he (p) : S.top p = S.top 1 := ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
    change |(S.top _).det| = |(S.top p).det|
    rw [he,he p]
  · have h₁ : (Module.finrank ℝ U : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    rw [S.abs_axis,radius,mul_div_cancel₀ _ h₁,Real.exp_log (show 0 < S.absDet p from abs_pos.mpr (S.top_det p))]

def normalized (p : P) := p * S.axis (-S.radius p)

theorem abs_normal (p : P) : S.absDet (S.normalized p) = 1 := by
  rw [normalized,map_mul,← S.abs_radius p,S.abs_axis,S.abs_axis,← Real.exp_add,
    mul_neg,add_neg_cancel,Real.exp_zero]

theorem A_normal_cont : Continuous (S.A ∘ S.normalized) := by
  have h : S.A ∘ S.normalized = fun p ↦ Real.exp (-S.radius p) • S.A p := by
    funext p
    rw [Function.comp_apply,normalized,S.A_mul,S.axis_spec,map_smul,D.left_eye]
  rw [h]
  exact S.radius_cont.neg.rexp.smul (continuous_fst.comp S.coord_cont)
end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
