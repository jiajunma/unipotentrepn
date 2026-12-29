import CombUnipotent.Analysis.NativeRallisSpectrumDegree

/-! # A highest-weight polynomial with controlled total degree -/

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
open MvPolynomial

variable {n : ℕ} {p : Tube.Polynomials n} {x : Fin n → ℤ}

def slots (n : ℕ) := Fintype.card (Slot (Fin n))

theorem highest_degree (hp : Skew.Compact.Model p x) {N : ℕ} (hx : ∀ i, x i ≤ N) :
    p.totalDegree ≤ slots n * N := by
  rw [totalDegree]
  apply Finset.sup_le
  intro m hm
  have h (j : Slot (Fin n)) : m j ≤ N := by
    have h₁ : m j ≤ Skew.degree m j.1 :=
      (Finset.single_le_sum (f := fun a ↦ m (j.1,a)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j.2)).trans (Nat.le_add_right _ _)
    have ht : (Skew.degree m j.1 : ℤ) = x j.1.1 := by
      exact_mod_cast Skew.degree_eq (mem_support_iff.mp hm) (hp.degree j.1)
    exact h₁.trans (by exact_mod_cast ht.le.trans (hx j.1.1))
  calc
    _ ≤ ∑ _j ∈ m.support, N := Finset.sum_le_sum fun j _ ↦ h j
    _ = m.support.card * N := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)

theorem controlled (hx : Antitone x) :
    ∃ a p, Skew.Compact.Model p (liftWeight x a) ∧
    (p.totalDegree:ℝ) + 1 ≤ ((slots n:ℝ) * 2*n + 1) * (1 + ‖x‖) := by
  let a : ℤ := ∑ i, |x i|
  have h₀ : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ha (i : Fin n) : |x i| ≤ a :=
    Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have ht : Antitone (liftWeight x a) := fun _ _ he ↦ add_le_add_left (hx he) a
  have h (i : Fin n) : 0 ≤ liftWeight x a i ∧ liftWeight x a i ≤ ((2*a).toNat:ℤ) := by
    have h₁ := (abs_le.mp (ha i)).1
    have h₂ := (abs_le.mp (ha i)).2
    rw [liftWeight]
    omega
  obtain ⟨p,hp⟩ := Skew.Compact.build ht (2*a).toNat h
  refine ⟨a,p,hp,?_⟩
  have hd := highest_degree hp (N := (2*a).toNat) (fun i ↦ (h i).2)
  have hl : (p.totalDegree:ℝ) ≤ (slots n:ℝ) * (2*a).toNat := by exact_mod_cast hd
  have he : ((2*a).toNat:ℝ) = 2*(a:ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_mul,Int.cast_ofNat]
  rw [he] at hl
  have hu : (a:ℝ) ≤ n * ‖x‖ := by
    dsimp [a]
    rw [Int.cast_sum]
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ ‖x‖) (fun i _ ↦ ?_)) (by simp)
    rw [Int.cast_abs]
    exact norm_le_pi_norm x i
  have hh := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (slots n))
  nlinarith [norm_nonneg x,mul_nonneg (Nat.cast_nonneg (α := ℝ) (slots n))
    (Nat.cast_nonneg (α := ℝ) n)]
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
