import CombUnipotent.Analysis.NativeRallisDilationDenominator

/-! # Exponential cost and both moments for the normalized dilations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]

open Diagonal.Forms
variable {ψ : u.frame.native.large →* ℂ} {Y Y' : Sections R}
  (B : ScalarSection u ψ Y) (y : Y.X)

variable (B' : ScalarSection u (reciprocal ψ) Y') (b : Y'.X)

def weight (n : ℕ) := (denominator B y B' b n)⁻¹ * (gamma ψ n)⁻¹

theorem weight_value (n : ℕ) (x : R.native.K) :
    B.compact (weight B y B' b n • Y.τ ((stretch u).val^n) y) x =
      (denominator B y B' b n)⁻¹ * scaled B y n x := by
  rw [weight,map_smul,smul_apply,smul_eq_mul,scaled,smul_apply,smul_eq_mul,mul_assoc]

theorem gamma_pow (ψ : u.frame.native.large →* ℂ) (n : ℕ) :
    gamma ψ n = (gamma ψ 1)^n := by
  unfold gamma back
  rw [pow_one,← inv_pow,map_pow]

variable {c H : ℝ}

theorem weight_bound (hc : 0 < c) (hd : ∀ n, c ≤ ‖denominator B y B' b n‖) (n : ℕ) :
    ‖weight B y B' b n‖ ≤ c⁻¹ * ‖(gamma ψ 1)⁻¹‖^n := by
  rw [weight,norm_mul,gamma_pow,← inv_pow,norm_pow,norm_inv]
  have hi := one_div_le_one_div_of_le hc (hd n)
  simp only [one_div] at hi
  exact mul_le_mul_of_nonneg_right hi (by positivity)

theorem normalized_moments {δ : R.native.K → ℝ} (hc : 0 < c) (hH : 0 ≤ H)
    (h : ∀ n, c ≤ ‖denominator B y B' b n‖ ∧ (∫ x, ‖scaled B y n x‖ ∂R.dk) ≤ H ∧
      (∫ x, ‖scaled B y n x‖ * δ x ∂R.dk) ≤ (1/2:ℝ)^n * H) :
    Moments R.dk (restricted ψ) (fun n ↦
      B.compact (weight B y B' b n • Y.τ ((stretch u).val^n) y)) (B'.compact b) δ (c⁻¹*H) := by
  have hd (n) : ‖(denominator B y B' b n)⁻¹‖ ≤ c⁻¹ := by
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hc (h n).1
  refine ⟨by positivity,fun _ ↦ covariant B _,fun n ↦ ?_,fun n ↦ ?_,fun n ↦ ?_⟩
  · simp only [weight_value,mul_assoc,integral_const_mul]
    exact inv_mul_cancel₀ (norm_pos_iff.mp (hc.trans_le (h n).1))
  · simp only [weight_value,norm_mul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h n).2.1 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hd n) hH)
  simp only [weight_value,norm_mul,mul_assoc,integral_const_mul]
  rw [mul_left_comm ((1/2:ℝ)^n)]
  exact (mul_le_mul_of_nonneg_left (h n).2.2 (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (hd n) (by positivity))

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
