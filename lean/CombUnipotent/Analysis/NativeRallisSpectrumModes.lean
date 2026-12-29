import CombUnipotent.Analysis.NativeRallisSpectrumEstimate

/-! # Reading the largest integral weight from diagonal compact rotations -/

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
variable {R : ClassicalGroup} {Y : Sections R}

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {j : Cases s xs} {u : F.Coordinates j}
  {ψ : u.frame.native.large →* ℂ} (S : ScalarSection u ψ Y)
  {V W : Submodule ℂ Y.X}

open Theory.SiegelBarrier (pair definite adjoint)


open Complex (I)
variable {n : ℕ} (D : Tube.Picture S n) (C : D.Types)

def frequencyAt (x : Fin n → ℤ) (i : Fin n) := ((x i:ℂ) - n) * I

def Modes : Prop :=
  ∃ (d : Fin n → ℝ → R.native.K) (A : Fin n → Y.X →L[ℂ] Y.X),
    (∀ i, Direction (d i)) ∧ (∀ i, Generates Y (d i) (A i)) ∧
    ∀ x, Antitone x → ∀ i, ∃ v ∈ C.label x, v ≠ 0 ∧ A i v = frequencyAt x i • v

theorem largest_frequency (hn : 0 < n) (x : Fin n → ℤ) :
    ∃ i, 1 + ‖x‖ ≤ ((n:ℝ)+2) * ‖1 - conj (frequencyAt x i)‖ := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖x i‖) Finset.univ_nonempty
  have h : ‖x‖ ≤ ‖x i‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ hi j (Finset.mem_univ j)
  have ha : 1 ≤ ‖1-conj (frequencyAt x i)‖ := by
    simpa [frequencyAt,Complex.mul_re] using Complex.abs_re_le_norm (1-conj (frequencyAt x i))
  have hb : |(x i:ℝ) - n| ≤ ‖1-conj (frequencyAt x i)‖ := by
    simpa [frequencyAt,Complex.mul_im] using Complex.abs_im_le_norm (1-conj (frequencyAt x i))
  refine ⟨i,?_⟩
  have hl : ‖x i‖ ≤ |(x i:ℝ) - n| + (n:ℝ) := by
    rw [Int.norm_eq_abs]
    simpa using abs_sub_le (x i:ℝ) n 0
  nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)]

theorem weighted (hm : CW.ModuleOf R Y.τ) (hn : 0 < n) (h : Modes S D C)
    (x : Y.X) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w (hw : Antitone w),
      (1+‖w‖)^m * ‖S.compact (component S (C.simple w hw) x)‖ ≤
        B * finrank ℂ (C.label w) := by
  obtain ⟨d,A,hd,hA,hc⟩ := h
  obtain ⟨K,hK,hb⟩ := simultaneous S hm (countable S C) x m d A hd hA
  refine ⟨((n:ℝ)+2)^m*K,by positivity,fun w hw ↦ ?_⟩
  obtain ⟨i,hi⟩ := largest_frequency hn w
  obtain ⟨v,hv,hne,he⟩ := hc w hw i
  have ht := hb i (C.label w) (C.simple w hw) v hv hne _ he
  have hs := pow_le_pow_left₀ (by positivity) hi m
  refine le_trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) ?_
  rw [mul_pow,mul_assoc,mul_assoc,mul_comm K]
  exact mul_le_mul_of_nonneg_left ht (by positivity)
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
