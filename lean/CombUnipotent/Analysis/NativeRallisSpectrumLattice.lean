import Mathlib.Analysis.Calculus.SmoothSeries
import CombUnipotent.Analysis.NativeRallisSpectrumDimension

/-! # An elementary summable majorant on the integral weight lattice -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum
open Fischer Fischer.Skew Fischer.Skew.Compact
variable {n : ℕ} {x y : Fin n → ℤ} {i : Fin n}


theorem integers_sum : Summable (fun a : ℤ ↦ ((1 + ‖a‖)^2)⁻¹) := by
  have h : Summable (fun a : ℕ ↦ ((1 + (a:ℝ))^2)⁻¹) := by
    apply summable_of_sum_range_le (c := 2) (fun i ↦ by positivity)
    intro N
    let u (i : ℕ) := 2 / (1 + (i:ℝ))
    calc
      _ ≤ ∑ i ∈ Finset.range N, (u i - u (i+1)) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [u]
        push_cast
        field_simp
        linarith [Nat.cast_nonneg (α := ℝ) i]
      _ = u 0 - u N := Finset.sum_range_sub' _ _
      _ ≤ 2 := by
        have hz : u 0 = 2 := by norm_num [u]
        rw [hz]
        exact sub_le_self _ (by dsimp [u]; positivity)
  apply Summable.of_nat_of_neg <;> simpa [Int.norm_natCast] using h

def majorant (x : Fin n → ℤ) := ∏ i, ((1 + ‖x i‖)^2)⁻¹

theorem majorant_nonneg (x : Fin n → ℤ) : 0 ≤ majorant x :=
  Finset.prod_nonneg fun _ _ ↦ by positivity

theorem lattice_sum (n : ℕ) : Summable (majorant (n := n)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ ↦ ℤ)
    apply e.summable_iff.mp
    have he (a : ℤ) (x : Fin n → ℤ) :
        majorant (e (a,x)) = ((1+‖a‖)^2)⁻¹ * majorant x := by
      simp [majorant,e,Fin.prod_univ_succ,Fin.consEquiv_apply,mul_comm]
    apply (summable_prod_of_nonneg (fun i ↦ majorant_nonneg _)).mpr
    constructor
    · intro a
      simpa only [Function.comp_apply,he] using ih.mul_left (((1+‖a‖)^2)⁻¹)
    simpa only [Function.comp_apply,he,tsum_mul_left] using
      integers_sum.mul_right (∑' x : Fin n → ℤ, majorant x)

theorem lattice_bound (x : Fin n → ℤ) : ((1+‖x‖)^(2*n))⁻¹ ≤ majorant x := by
  have he : ((1+‖x‖)^(2*n))⁻¹ = ∏ _ : Fin n, ((1+‖x‖)^2)⁻¹ := by
    simp [pow_mul]
  rw [he]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro i _
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_le_pi_norm x i) 1) 2)
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
