import CombUnipotent.Analysis.NativeRallisSpectrumProduct

/-! # Polynomial bound for the inverse multiplier on the full integral lattice -/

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


theorem offset_size (x : Fin n → ℤ) (i : Fin n) :
    1 ≤ ‖(offset x i:ℂ)‖ ∧ ‖(offset x i:ℂ)‖ ≤ (2*(n:ℝ)+2) * (1+‖x‖) := by
  have he : ‖(offset x i:ℂ)‖ = |(offset x i:ℝ)| := by simp
  rw [he]
  constructor
  · have ht : 1 ≤ |offset x i| := by
      have := abs_pos.mpr (offset_ne x i)
      omega
    exact_mod_cast ht
  have hi : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  have hx : |(x i:ℝ)| ≤ ‖x‖ := norm_le_pi_norm x i
  have hn : 1 + ‖x‖ + 2*n ≤ (2*(n:ℝ)+2) * (1+‖x‖) := by
    nlinarith [norm_nonneg x,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg x)]
  apply le_trans _ hn
  simp only [offset]
  split
  · simp only [Int.cast_one,abs_one]
    linarith [norm_nonneg x,Nat.cast_nonneg (α := ℝ) n]
  push_cast
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val,Nat.cast_nonneg (α := ℝ) n]

theorem scale_size (r : Bool) (x : Fin n → ℤ) :
    ‖scale r x‖ ≤ (2*(n:ℝ)+2)^n * (1+‖x‖)^n := by
  have hl : 1 ≤ ‖weight x‖ := by
    rw [weight,norm_prod]
    exact Finset.one_le_prod₀ fun i _ ↦ (offset_size x i).1
  have hu : ‖weight x‖ ≤ (2*(n:ℝ)+2)^n * (1+‖x‖)^n := by
    rw [weight,norm_prod,← mul_pow]
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i ↦ ‖(offset x i:ℂ)‖)
      (g := fun _ ↦ (2*(n:ℝ)+2) * (1+‖x‖)) (fun _ _ ↦ norm_nonneg _)
        (fun i _ ↦ (offset_size x i).2)
    simpa using h
  cases r
  · exact hu
  change ‖(weight x)⁻¹‖ ≤ _
  rw [norm_inv]
  exact le_trans (inv_le_one_of_one_le₀ hl) (hl.trans hu)

theorem division_growth {r : Bool} {l : (Fin n → ℤ) → ℂ} (h : Recurs r l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, Antitone x → ‖(l x)⁻¹‖ ≤ C * (1+‖x‖)^n := by
  let b (z : Fin n → ℤ) := l z * scale r z
  let M := ∑ j : Fin (2*n+1), ‖(b (SiegelTube.scalar n j))⁻¹‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨M * (2*(n:ℝ)+2)^n,by positivity,fun x hx ↦ ?_⟩
  obtain ⟨j,hj,_⟩ := SiegelTube.cells hx
  have he : b x = b (SiegelTube.scalar n j) := constant_link h hj
  have hb : ‖(b x)⁻¹‖ ≤ M := by
    rw [he]
    exact Finset.single_le_sum (f := fun j ↦ ‖(b (SiegelTube.scalar n j))⁻¹‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
  have hid : (l x)⁻¹ = (b x)⁻¹ * scale r x := by
    rw [show b x = l x * scale r x from rfl,mul_inv,
      mul_assoc,inv_mul_cancel₀ (scale_ne r x),mul_one]
  rw [hid,norm_mul,mul_assoc]
  exact mul_le_mul hb (scale_size r x) (norm_nonneg _) hM
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
