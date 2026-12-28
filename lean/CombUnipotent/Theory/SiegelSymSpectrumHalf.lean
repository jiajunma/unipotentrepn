import CombUnipotent.Theory.SiegelSymSpectrumLines

/-! # Lee–Zhu labels and half-weights -/

noncomputable section

namespace BMSZ.Theory.SiegelSymSpectrum
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open Fischer SiegelSymmetric SiegelCongruence SiegelSymCasimir
open Skew.Compact (Adjacent liftWeight)
open ClassicalGroup.Family.SiegelFactors
open Tube (star)

variable {n d : ℕ} {x y : Fin n → ℤ} {i : Fin n}

def full (d : ℕ) (x : Fin n → ℤ) (i : Fin n) : ℤ := 2*x i + d

def half (d : ℕ) (x : Fin n → ℤ) (i : Fin n) : ℤ := (x i - d) / 2

theorem full_weight (hx : Antitone x) (d : ℕ) : Weight d (full d x) := by
  refine ⟨fun i j h ↦ ?_,fun i ↦ ?_⟩
  · have := hx h
    unfold full
    omega
  unfold full
  omega

theorem half_full (d : ℕ) (x : Fin n → ℤ) : half d (full d x) = x := by
  funext i
  unfold half full
  omega

theorem full_half (hx : Weight d x) (i : Fin n) : full d (half d x) i = x i := by
  have := hx.parity i
  rw [full,half]
  omega

theorem ordered (hx : Weight d x) : Antitone (half d x) := by
  intro i j h
  have := hx.order h
  unfold half
  omega

theorem adjacent (hx : Weight d x) (hy : Weight d y)
    (h : y i = x i + 2) (hs : ∀ j, j ≠ i → y j = x j) :
    Adjacent (half d x) (half d y) i := by
  refine ⟨ordered hx,ordered hy,?_,?_⟩
  · unfold half
    omega
  intro j hj
  rw [half,half,hs j hj]

end BMSZ.Theory.SiegelSymSpectrum
