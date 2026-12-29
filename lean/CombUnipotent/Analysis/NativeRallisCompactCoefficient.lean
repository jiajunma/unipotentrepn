import CombUnipotent.Analysis.NativeRallisAbsolute
import CombUnipotent.Analysis.NativeRallisMean

/-! # Compact pairing on an arbitrary plane, with the original Haar mass -/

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
open Cutoff Filter

variable (P : SiegelLength.Plane R) {χ : P.P →* ℂ} {ν : ℝ}

theorem compact_coefficient (e : exponentOn P χ ν)
    {f : R.G → ℂ} {x : C(R.native.K,ℂ)} (h : fromCompact P χ f x)
    (g : R.G) (y : C(R.native.K,ℂ)) :
    ‖Cutoff.pairing R.dk (fun k : R.native.K ↦ f (k.val * g)) y‖ ≤
      averageMajorant R ν (R.native.coord g) * ‖x‖ * ‖y‖ := by
  obtain ⟨r⟩ := align P.frame
  obtain ⟨a,b,hg⟩ := kak g
  let F (k : R.native.K) := f (k.val * g) * y k
  have he : Cutoff.pairing R.dk (fun k : R.native.K ↦ f (k.val * g)) y =
      ∫ k, F (r.u⁻¹ * k * a⁻¹) ∂R.dk := by
    rw [integral_mul_left_eq_self (μ := R.dk) (fun k ↦ F (k * a⁻¹)) r.u⁻¹,
      integral_mul_right_eq_self F a⁻¹]
    rfl
  have hi := (continuous_mean_integrand R ν (R.native.coord g)).integrable_of_hasCompactSupport (μ := R.dk)
    (HasCompactSupport.of_compactSpace _)
  rw [he,average_on R ν (ordered g),mean,← integral_mul_const,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hi.mul_const ‖x‖).mul_const ‖y‖)
  refine Eventually.of_forall fun k ↦ ?_
  have hkg : (r.u⁻¹ * k * a⁻¹).val * g =
      (r.u:R.G)⁻¹ * (k.val * axial R (R.native.coord g)) * b := by
    refine (congrArg (fun x ↦ (r.u⁻¹ * k * a⁻¹).val * x) hg).trans ?_
    simp [mul_assoc]
  dsimp only [F]
  rw [norm_mul,hkg]
  exact mul_le_mul (absolute_iwasawa r e h _ b) (y.norm_coe_le_norm _) (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

end SplitPlane
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
